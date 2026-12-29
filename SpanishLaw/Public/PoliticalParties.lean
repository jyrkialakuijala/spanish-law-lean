import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Public.Elections

/-!
# Political parties: creation, statutes, members, donations, debts, linked foundations, sanctions

Ley Orgánica 6/2002 and Ley Orgánica 8/2007. Limits of electoral spending and payments into electoral accounts are in `Elections`.
The sums of the act of 2007 are those printed. They follow the consumer price index each year ([LO:2007:8 art. da-9] «Los límites cuantitativos previstos en los artículos 4, apartado cuatro, y 5 de la presente Ley se actualizarán cada año de conformidad con el incremento del índice de precios al consumo.»; [LO:2007:8 art. da-6] «se adecuarán anualmente al índice de precios al consumo»), so the limits in force are inputs of the rules below.

COVERS LO:2002:6 1-5, 7, 8, 9-bis, 10, 12, 12-bis, da-4
COVERS LO:2007:8 1, 4-8, 12, 14, 14-bis, 15, 17, 17-bis, 18, da-6, da-7, da-9, da-11, da-13, da-15
LEFT OUT LO:2002:6 4: end of the registration by suspension or judicial dissolution
LEFT OUT LO:2002:6 5: suspension of the term when crime is suspected and the prosecutor is told
LEFT OUT LO:2002:6 7: calling of meetings and majorities are for the statutes
LEFT OUT LO:2002:6 10: grounds of judicial dissolution, judged by the courts
LEFT OUT LO:2002:6 12: liquidation after judicial dissolution, successor parties
LEFT OUT LO:2007:8 14: contents of the books and accounts, accounts of parliamentary groups
LEFT OUT LO:2007:8 17: general responsibility outside the act
LEFT OUT LO:2007:8 18: contents of the acts of the procedure, information before the opening
LEFT OUT LO:2007:8 da-7: presumptions of control over entities, own rules of foundations
LEFT OUT LO:2007:8 da-13: confidentiality in the contracts of the party
-/

namespace SpanishLaw.Public.PoliticalParties

open SpanishLaw.Core

/-! ## Creation -/

/-- [LO:2002:6 art. 2] «Los promotores de un partido político deben ser personas físicas, mayores de edad, que se encuentren en el pleno ejercicio de sus derechos, no estén sujetos a ninguna condición legal para el ejercicio de los mismos y no hayan sido penalmente condenados por asociación ilícita, o por alguno de los delitos graves previstos en los Títulos XXI a XXIV del Código Penal. Esta última causa de incapacidad no afectará a quienes hayan sido judicialmente rehabilitados.»
    [LO:2002:6 art. 1] «Los ciudadanos de la Unión Europea podrán crear libremente partidos políticos» -/
structure Founder where
  naturalPerson : Bool
  citizenOfTheUnion : Bool
  age : Nat
  fullRights : Bool
  convictedOfListedCrime : Bool
  rehabilitatedByCourt : Bool
  deriving DecidableEq, Repr
def Founder.able (f : Founder) : Bool :=
  f.naturalPerson && f.citizenOfTheUnion && decide (18 ≤ f.age) && f.fullRights && (!f.convictedOfListedCrime || f.rehabilitatedByCourt)

theorem company_cannot_found (f : Founder) (h : f.naturalPerson = false) : f.able = false := by simp [Founder.able, h]

/-- The founding document. Name: no error about identity, not like that of a registered, merged or banned party, a person, an older body or a registered trade mark.
    [LO:2002:6 art. 3] «El acuerdo de constitución habrá de formalizarse mediante acta fundacional, que deberá constar en documento público y contener, en todo caso, la identificación personal de los promotores, la denominación del partido que se propone constituir, los integrantes de los órganos directivos provisionales, el domicilio y los estatutos» «no podrá coincidir, asemejarse o identificarse, aun fonéticamente, con la de ningún otro partido previamente inscrito en el Registro» «Tampoco con la identificación de personas físicas, o con la denominación de entidades preexistentes o marcas registradas.» -/
structure Foundation where
  publicDocument : Bool
  foundersIdentified : Bool
  provisionalOrgans : Bool
  seat : Bool
  statutes : Bool
  nameFree : Bool
  deriving DecidableEq, Repr
def Foundation.complete (f : Foundation) : Bool :=
  f.publicDocument && f.foundersIdentified && f.provisionalOrgans && f.seat && f.statutes && f.nameFree

/-- Last day for the ministry, in working days as in any administrative procedure; after it the party counts as registered, unless the term stands suspended (defects of form not yet mended, suspicion of crime).
    [LO:2002:6 art. 4] «Dentro de los veinte días siguientes a la presentación de la documentación completa en el Registro de Partidos Políticos, el Ministerio del Interior procederá a practicar la inscripción del partido.» «Salvo en los casos de suspensión del plazo a que se refiere el apartado anterior, transcurridos los veinte días de que dispone el Ministerio del Interior, se entenderá producida la inscripción, que confiere la personalidad jurídica»
    [LO:2002:6 art. 5] «Cuando se adviertan defectos formales en el acta fundacional o en la documentación que la acompaña» «el plazo de inscripción se suspenderá desde el momento de la notificación y se reanudará una vez que los mismos hayan sido debidamente corregidos» -/
def registrationLastDay (p : Place) (completeFiled : Date) : Date := adminDaysExpiry p completeFiled 20
def hasPersonality (p : Place) (registered : Bool) (completeFiled : Date) (suspended : Bool) (today : Date) : Bool :=
  registered || (!suspended && decide (registrationLastDay p completeFiled < today))

theorem suspended_never_by_silence (p : Place) (f t : Date) : hasPersonality p false f true t = false := by simp [hasPersonality]

/-- Who answers for a contract signed in the name of a party that is not registered: the founders, each for all.
    [LO:2002:6 art. 4] «Los promotores de partidos no inscritos responderán personal y solidariamente de las obligaciones contraídas con terceros, cuando hubieren manifestado actuar en nombre del partido.» -/
inductive Debtor where
  | party | foundersJointlyAndSeverally
  deriving DecidableEq, Repr
def debtorOfContract (personalityWhenSigned : Bool) : Debtor := if personalityWhenSigned then .party else .foundersJointlyAndSeverally

/-! ## Statutes and members -/

/-- Points the statutes cannot do without and that turn up in disputes. `termYears`: how often the organs are renewed.
    [LO:2002:6 art. 3] «Los estatutos de los partidos políticos tendrán, al menos, el siguiente contenido» «los plazos para su renovación que habrá de efectuarse como máximo cada cuatro años» «mediante sufragio libre y secreto» «El procedimiento de reclamación de los afiliados frente a los acuerdos y decisiones de los órganos del partido.» «El cargo u órgano encargado de la defensa y garantía de los derechos del afiliado.» «No obstante lo anterior, se establecerá en todo caso, la suspensión cautelar automática de la afiliación de los afiliados incursos en un proceso penal respecto de los cuales se haya dictado auto de apertura de juicio oral por un delito relacionado con la corrupción así como la sanción de expulsión del partido de aquellos que hayan sido condenados por alguno de esos delitos.»
    [LO:2002:6 art. 7] «deberán ser provistos mediante sufragio libre y secreto» «los partidos deberán tener una asamblea general del conjunto de sus miembros, que podrán actuar directamente o por medio de compromisarios» -/
structure Statutes where
  termYears : Nat
  organsBySecretVote : Bool
  generalAssembly : Bool
  complaintProcedure : Bool
  defenderOfMembers : Bool
  contradictoryDiscipline : Bool
  automaticSuspensionOnTrialForCorruption : Bool
  expulsionOnConvictionForCorruption : Bool
  deriving DecidableEq, Repr
def Statutes.sufficient (s : Statutes) : Bool :=
  decide (0 < s.termYears) && decide (s.termYears ≤ 4) && s.organsBySecretVote && s.generalAssembly && s.complaintProcedure && s.defenderOfMembers && s.contradictoryDiscipline &&
    s.automaticSuspensionOnTrialForCorruption && s.expulsionOnConvictionForCorruption

theorem five_year_term_fails (s : Statutes) (h : 4 < s.termYears) : s.sufficient = false := by simp [Statutes.sufficient]; omega

/-- Outside the statutes: a plan of equality and a protocol against *violencia machista*, since 22 August 2024, and a system of prevention of crimes.
    [LO:2002:6 art. 7] «Los partidos políticos deben tener un plan de igualdad interno» «deben establecer un protocolo de actuación ante la violencia machista»
    [LO:2002:6 art. 9-bis] «Los partidos políticos deberán adoptar en sus normas internas un sistema de prevención de conductas contrarias al ordenamiento jurídico y de supervisión» -/
def equalityPlanRequired (day : Date) : Bool := decide ((⟨2024, 8, 22⟩ : Date) ≤ day)

/-- Changes of statutes and organs go to the register within three months and on the web page. [LO:2002:6 art. 3] «en el plazo máximo de tres meses desde dicha modificación y, en todo caso, durante el primer trimestre de cada año» -/
def changeNoticeLastDay (p : Place) (changed : Date) : Date := adminExpiry p changed (.months 3)

/-- [LO:2002:6 art. 8] «Los afiliados a los partidos políticos deben ser personas físicas, mayores de edad, y no tener limitada ni restringida su capacidad de obrar.» Under eighteen only the youth organisation is open: [LO:2002:6 art. 2] «Los partidos políticos constituidos podrán establecer en sus estatutos la creación y reconocimiento de organizaciones juveniles.» -/
def mayBeMember (naturalPerson : Bool) (age : Nat) (capacityRestricted : Bool) : Bool := naturalPerson && decide (18 ≤ age) && !capacityRestricted

/-- A clause that binds a member to stay is without effect. [LO:2002:6 art. 1] «Nadie puede ser obligado a constituir un partido o a integrarse o a permanecer en el mismo.» -/
def mayLeaveAtAnyTime : Bool := true

/-- Members of one kind have equal rights. `fullMember`: the kind most closely bound to the party, which has the rights of the act whatever the statutes say; the other kinds have those of the statutes.
    [LO:2002:6 art. 8] «Los afiliados de una misma modalidad tendrán iguales derechos y deberes.» «incluyendo, en todo caso, respecto a los de mayor vinculación al partido político, los siguientes» «A ser electores y elegibles para los cargos del mismo.» «A impugnar los acuerdos de los órganos del partido que estimen contrarios a la Ley o a los estatutos.» «El resto de afiliados gozarán de los derechos que determinen los estatutos.» -/
def mayVoteInParty (fullMember statutesGrant : Bool) : Bool := fullMember || statutesGrant

/-- A sanction needs its rule in the statutes and four things in the procedure.
    [LO:2002:6 art. 3] «deberá instruirse de forma contradictoria y en el que deberá garantizarse el derecho del afiliado a ser informado de los hechos que dan lugar a su incoación, a ser oído con carácter previo a la imposición de sanciones y a que el eventual acuerdo sancionatorio sea motivado» -/
structure Discipline where
  ruleInStatutes : Bool
  contradictory : Bool
  informedOfFacts : Bool
  heardBefore : Bool
  reasoned : Bool
  deriving DecidableEq, Repr
def Discipline.lawful (d : Discipline) : Bool := d.ruleInStatutes && d.contradictory && d.informedOfFacts && d.heardBefore && d.reasoned

theorem unheard_member_wins (d : Discipline) (h : d.heardBefore = false) : d.lawful = false := by simp [Discipline.lawful, h]

/-- What the opening of the trial and the conviction do to a member. The act does not say that the conviction must be final. For other crimes the statutes decide. -/
inductive Stage where
  | investigation | trialOpened | convicted
  deriving DecidableEq, Repr
inductive Effect where
  | none_ | suspended | expelled | asStatutesSay
  deriving DecidableEq, Repr
def effectOnMember (corruption : Bool) : Stage → Effect
  | .investigation => .asStatutesSay
  | .trialOpened => if corruption then .suspended else .asStatutesSay
  | .convicted => if corruption then .expelled else .asStatutesSay

/-! ### End of a party -/

/-- No voluntary dissolution once a case on its unlawfulness has begun. [LO:2002:6 art. 10] «No podrá, por el contrario, acordarse la disolución voluntaria de un partido político cuando se haya iniciado un proceso de declaración judicial de ilegalidad del mismo» «La disolución surtirá efectos desde su anotación en el Registro de Partidos Políticos» -/
def mayDissolveItself (illegalityCaseBegun : Bool) : Bool := !illegalityCaseBegun

/-- Years and months are full ones that have passed. Grounds to ask the court to declare the party extinct, after a warning of six months. The double of the term of article 3.2.i is taken as twice the four years that provision allows.
    [LO:2002:6 art. 12-bis] «No haber adaptado sus estatutos a las leyes que resulten de aplicación en los plazos que éstas prevean en cada caso.» «transcurrido el doble del plazo previsto en el artículo 3.2, letra i)» «No haber presentado sus cuentas anuales durante 3 ejercicios consecutivos o cuatro alternos, sin perjuicio de las responsabilidades que pudieran derivarse de la falta de presentación de las cuentas.» «para que, en el plazo de 6 meses, proceda a justificar» -/
structure Dormant where
  statutesNotAdapted : Bool
  yearsWithoutRenewal : Nat
  consecutiveYearsWithoutAccounts : Nat
  alternateYearsWithoutAccounts : Nat
  deriving DecidableEq, Repr
def Dormant.extinctionMayBeAsked (d : Dormant) (monthsSinceWarning : Nat) (cured : Bool) : Bool :=
  (d.statutesNotAdapted || decide (8 ≤ d.yearsWithoutRenewal) || decide (3 ≤ d.consecutiveYearsWithoutAccounts) || decide (4 ≤ d.alternateYearsWithoutAccounts)) &&
    decide (6 ≤ monthsSinceWarning) && !cured

theorem warning_can_be_answered (d : Dormant) (m : Nat) : d.extinctionMayBeAsked m true = false := by simp [Dormant.extinctionMayBeAsked]

/-! ## Donations -/

inductive Donor where
  /-- Natural person, Spanish or foreign, whose business has no current contract with the public sector. -/
  | person
  /-- Natural person who, in business, is party to a current contract under the law on public contracts. -/
  | personWithPublicContract
  | legalPerson
  | entityWithoutPersonality
  /-- Government, public body or public company of another State, or a company linked to one. -/
  | foreignPublicBody
  | unidentified
  deriving DecidableEq, Repr

inductive Thing where
  | money | movableInKind | realEstate
  deriving DecidableEq, Repr

structure Gift where
  donor : Donor
  thing : Thing
  /-- In cents. -/
  value : Nat
  /-- Tied to a certain use or project. -/
  forAPurpose : Bool
  revocable : Bool
  /-- For gifts in kind: certificate of the party with the public or other authentic document of delivery, which says that the gift is irrevocable. -/
  documented : Bool
  deriving DecidableEq, Repr

/-- [LO:2007:8 art. 1] «la expresión «partido político» comprenderá, en su caso, al conjunto de entidades mencionadas anteriormente»: federations, coalitions and groups of voters too.
    [LO:2007:8 art. 4] «Los partidos políticos podrán recibir donaciones no finalistas, nominativas, en dinero o en especie, procedentes de personas físicas, dentro de los límites» «que tendrán carácter irrevocable» «Los partidos políticos no podrán aceptar o recibir, directa o indirectamente, donaciones de personas físicas que, en ejercicio de una actividad económica o profesional, sean parte de un contrato vigente de los previstos en la legislación de contratos del sector público.»
    [LO:2007:8 art. 5] «Donaciones anónimas, finalistas o revocables.» «Donaciones procedentes de personas jurídicas y de entes sin personalidad jurídica.»
    [LO:2007:8 art. 7] «Los partidos políticos podrán recibir donaciones no finalistas, procedentes de personas físicas extranjeras, con los límites, requisitos y condiciones establecidas en la presente ley» «Los partidos no podrán aceptar ninguna forma de financiación por parte de Gobiernos y organismos, entidades o empresas públicas extranjeras o de empresas relacionadas directa o indirectamente con los mismos.» Not modelled: the exception for subsidies to parties that also work in another State. [LO:2007:8 art. da-11] «no será de aplicación a aquellos partidos políticos que desarrollen funciones políticas como partidos legalmente establecidos en otros Estados distintos del español, siempre que se trate de subvenciones fundamentadas en el desarrollo de dichas funciones» -/
def Gift.admissible (g : Gift) : Bool := g.donor == .person && !g.forAPurpose && !g.revocable && (g.thing == .money || g.documented)

/-- What the party may keep, in cents. `limit`: the yearly limit in force (printed: 50.000 euros); `earlier`: gifts in money and movables of the same person kept this year. The limit counts for each donor and party, so spouses count each for one. Real estate with its papers has no limit.
    [LO:2007:8 art. 5] «Donaciones procedentes de una misma persona superiores a 50.000 euros anuales.» «Se exceptúan del límite previsto en la letra b) las donaciones en especie de bienes inmuebles, siempre que se cumplan los requisitos establecidos en el artículo 4.2, letra e).» -/
def printedYearlyLimit : NatCents := euros 50000
def Gift.kept (g : Gift) (limit earlier : Nat) : Nat :=
  if !g.admissible then 0 else if g.thing == .realEstate then g.value else min g.value (limit - earlier)

/-- What goes back to the donor, or to the Treasury when that is not possible.
    [LO:2007:8 art. 4] «se procederá a la devolución del exceso al donante. Cuando ello no haya resultado posible, la cantidad o el equivalente del bien en metálico, se ingresará en el Tesoro en el plazo de tres meses desde el cierre del ejercicio.» «cuando excepcionalmente no haya sido posible proceder a la identificación de un donante, el importe de la donación se ingresará en el Tesoro» «Lo dispuesto en las letras anteriores será de aplicación a los supuestos de recepción de donaciones a través de mecanismos de financiación participativa.» -/
def Gift.toGiveBack (g : Gift) (limit earlier : Nat) : Nat := g.value - g.kept limit earlier

theorem kept_and_returned (g : Gift) (l e : Nat) : g.kept l e + g.toGiveBack l e = g.value := by
  have : g.kept l e ≤ g.value := by unfold Gift.kept; repeat' split
                                    all_goals first | exact Nat.zero_le _ | exact Nat.le_refl _ | exact Nat.min_le_left _ _
  unfold Gift.toGiveBack; omega

/-- Splitting a sum over the year does not lift the limit. -/
theorem splitting_does_not_help (g : Gift) (l e : Nat) (h : g.thing ≠ .realEstate) (he : e ≤ l) : e + g.kept l e ≤ l := by
  unfold Gift.kept; repeat' split
  · omega
  · simp_all
  · have := Nat.min_le_right g.value (l - e); omega

theorem company_gift_is_nothing (g : Gift) (l e : Nat) (h : g.donor = .legalPerson) : g.kept l e = 0 := by simp [Gift.kept, Gift.admissible, h]

/-- 80.000 euros from one person: 30.000 go back. A flat of 200.000 with deed is kept. A sum given for the repair of a certain office is refused whole. -/
theorem worked_gifts : (Gift.mk .person .money (euros 80000) false false false).toGiveBack printedYearlyLimit 0 = euros 30000 ∧
    (Gift.mk .person .realEstate (euros 200000) false false true).kept printedYearlyLimit 0 = euros 200000 ∧
    (Gift.mk .person .money (euros 1000) true false false).kept printedYearlyLimit 0 = 0 := by decide

/-- Last day for the Treasury, and to move a gift paid by mistake into another account: three months from the end of the year.
    [LO:2007:8 art. 4] «Las cantidades donadas a los partidos políticos deberán abonarse en cuentas abiertas en entidades de crédito exclusivamente para dicho fin.» «aquel deberá proceder a su traspaso a una cuenta destinada exclusivamente a la recepción de donaciones en el plazo de tres meses desde el cierre del ejercicio» -/
def treasuryLastDay (year : Int) : Date := (⟨year, 12, 31⟩ : Date).addMonths 3
theorem end_of_march : treasuryLastDay 2026 = ⟨2027, 3, 31⟩ := by decide

/-- Gifts to be told to the Court of Auditors, within three months of acceptance; `threshold` printed as 25.000 euros.
    [LO:2007:8 art. 5] «Todas las donaciones superiores a 25.000 euros y en todo caso, las donaciones de bienes inmuebles, deberán ser objeto de notificación al Tribunal de Cuentas por el partido político en el plazo de tres meses desde su aceptación.» -/
def notified (g : Gift) (threshold : NatCents) : Bool := g.thing == .realEstate || decide (threshold < g.value)
def notificationLastDay (p : Place) (accepted : Date) : Date := adminExpiry p accepted (.months 3)

theorem exactly_25000_not_notified : notified (Gift.mk .person .money (euros 25000) false false false) (euros 25000) = false := by decide

/-- Not gifts: transfers between parties of one federation. Forbidden: a third person who pays the party's bills, whoever it is.
    [LO:2007:8 art. 4] «No tendrán la consideración de donaciones las entregas de efectivo, bienes muebles o inmuebles realizadas por partidos políticos pertenecientes a una misma unión, federación, confederación o coalición permanente» «Los partidos políticos no podrán aceptar que, directa o indirectamente, terceras personas asuman de forma efectiva el coste de sus adquisiciones de bienes, obras o servicios o de cualesquiera otros gastos que genere su actividad.» -/
def thirdPersonMayPayBills : Bool := false

/-- The party trades in nothing; income from its own work, assets and services needs the name of the payer from 300 euros on (updated each year).
    [LO:2007:8 art. 6] «Los partidos políticos no podrán desarrollar actividades de carácter mercantil de ninguna naturaleza.» «precisarán la identificación del transmitente cuando la transmisión patrimonial al partido político sea igual o superior a 300 euros» -/
def payerMustBeNamed (amount threshold : NatCents) : Bool := decide (threshold ≤ amount)

/-! ### Members' fees and contributions -/

inductive Payer where
  | member
  /-- Elected or high official, no member, who declares that the payment counts as a member's. -/
  | officialWhoDeclares
  | outsider
  deriving DecidableEq, Repr

/-- Is the payment a member's contribution, outside the rules on gifts? [LO:2007:8 art. da-15] «se considerarán a todos los efectos aportaciones de afiliados cuando así lo manifiesten los aportantes» [LO:2007:8 art. 4] «Los partidos políticos podrán recibir de acuerdo con sus estatutos, cuotas y aportaciones de sus afiliados.» -/
def Payer.asMember : Payer → Bool
  | .outsider => false
  | _ => true

/-- FINDING: the act sets no most for what a member pays in. The limit of article 5 and the bar on public contractors speak of gifts, and the provision on members refers to the statutes only. One who may give 50.000 euros as an outsider may, by the wording, give any sum as a member; the register at the Court of Auditors, above 25.000 euros a year, is the only control. It rests on the reading that *aportaciones* of members are no *donaciones*, as articles 2, 4 and 8 keep them apart.
    [LO:2007:8 art. 8] «Las cuotas y aportaciones de los afiliados deberán abonarse en cuentas de entidades de crédito abiertas exclusivamente para dicho fin.» «mediante domiciliación bancaria de una cuenta de la cual sea titular el afiliado, o mediante ingreso nominativo en la cuenta que designe el partido» «Todas las aportaciones que, de forma individual o acumulada, sean superiores a 25.000 euros y en todo caso, las de bienes inmuebles, deberán ser objeto de notificación al Tribunal de Cuentas por el partido político en el plazo de tres meses desde el cierre del ejercicio.» -/
def mostInMoney (p : Payer) (limit : NatCents) : Option NatCents := if p.asMember then none else some limit
theorem members_have_no_ceiling (l : NatCents) : mostInMoney .member l = none ∧ mostInMoney .officialWhoDeclares l = none ∧ mostInMoney .outsider l = some l := ⟨rfl, rfl, rfl⟩

/-- FINDING: two organic acts answer one question in two ways. The electoral act lets a legal person pay up to 10.000 euros into the electoral account of a party ([LO:1985:5 art. 129] «Ninguna persona, física o jurídica, puede aportar más de 10.000 euros»), the act on the finance of parties, whose subject is all their finance, lets it give nothing. The later and special one is followed here, so the payment is refused; the electoral act was not adapted.
    [LO:2007:8 art. 1] «La financiación de los partidos políticos, federaciones, coaliciones o agrupaciones de electores se ajustará a lo dispuesto en la presente Ley Orgánica.» -/
theorem two_acts_on_company_money : Elections.ceilingOfElectoralActAlone .companyWithoutPublicContracts .general = euros 10000 ∧
    ∀ g : Gift, g.donor = .legalPerson → g.kept printedYearlyLimit 0 = 0 := ⟨rfl, fun g h => company_gift_is_nothing g _ _ h⟩

/-- Deduction of fees and other contributions from the base of income tax: 600 euros a year, if they were paid in as article 8 asks (`justified`). Gifts have the deductions of Ley 49/2002 instead. [LO:2007:8 art. 12] «serán deducibles de la base imponible del Impuesto de la Renta de las Personas Físicas, con el límite de 600 euros anuales, siempre que dichas cuotas y aportaciones sean justificadas según el artículo 8.1» -/
def deductible (justified : Bool) (paid most : NatCents) : NatCents := if justified then min paid most else 0

/-! ### Debts with banks -/

/-- A bank may not forgive, nor go below the market rate, not even in a settlement. Rates in basis points.
    [LO:2007:8 art. 4] «sin que el tipo de interés que se aplique pueda ser inferior al que corresponda a las condiciones de mercado» «Las entidades de crédito no podrán efectuar condonaciones totales o parciales de deuda a los partidos políticos. A estos efectos se entiende por condonación la cancelación total o parcial del principal del crédito o de los intereses vencidos o la renegociación del tipo de interés por debajo de los aplicados en condiciones de mercado.» -/
structure DebtAgreement where
  /-- In cents, as the next. -/
  principalForgiven : Nat
  accruedInterestForgiven : Nat
  rate : BasisPoints
  marketRate : BasisPoints
  deriving DecidableEq, Repr
def DebtAgreement.lawful (d : DebtAgreement) : Bool := d.principalForgiven == 0 && d.accruedInterestForgiven == 0 && decide (d.marketRate ≤ d.rate)

/-- A longer term with market interest is open to the parties; it is told to the Court of Auditors and the Bank of Spain. -/
theorem more_time_is_lawful (r : BasisPoints) : (DebtAgreement.mk 0 0 r r).lawful = true := by simp [DebtAgreement.lawful]
theorem haircut_is_not (d : DebtAgreement) (h : 0 < d.principalForgiven) : d.lawful = false := by
  have : d.principalForgiven ≠ 0 := by omega
  simp [DebtAgreement.lawful, this]

/-! ### Linked foundations -/

/-- [LO:2007:8 art. da-7] «Que se constituya con una aportación mayoritaria, directa o indirecta, del partido político» «esté formado en más de un 50 por 100 por bienes o derechos aportados o cedidos por las referidas entidades» «pueda nombrar o destituir a la mayoría de los miembros del patronato» «Que sea designada como fundación vinculada por el partido político» -/
def foundationLinked (majorityFoundingShare : Bool) (assetsFromPartyBps : BasisPoints) (appointsMajority designated : Bool) : Bool :=
  majorityFoundingShare || decide (5000 < assetsFromPartyBps) || appointsMajority || designated

/-- A gift to a linked foundation: companies may give and there is no yearly limit, but no public body, no unknown donor, no natural person with a current public contract and no foreign public money (the other bars on gifts stay), no string attached, a resolution of the company that names the act, and a public document above 120.000 euros in money.
    [LO:2007:8 art. da-7] «En el caso de las donaciones, estarán sometidas a los límites y requisitos previstos en el capítulo segundo del título II, si bien, no será de aplicación lo previsto en el artículo 5.Uno, letras b) y c)» «Las donaciones procedentes de personas jurídicas requerirán siempre acuerdo adoptado en debida forma por el órgano o representante competente al efecto, haciendo constar de forma expresa el cumplimiento de las previsiones de la presente ley. Cuando estas donaciones sean de carácter monetario de importe superior a 120.000 euros, tendrán que formalizarse en documento público.» «no podrán aceptar o recibir directa o indirectamente, donaciones de organismos, entidades o empresas públicas» «todas las donaciones procedentes de personas jurídicas deberán ser objeto de notificación al Tribunal de Cuentas en el plazo de tres meses desde su aceptación» -/
structure FoundationGift where
  fromLegalPerson : Bool
  /-- Spanish public body or company, or a foreign one or a company linked to it. -/
  fromPublicBody : Bool
  donorIdentified : Bool
  /-- Natural person who, in business, is party to a current contract of the public sector. -/
  personWithPublicContract : Bool
  money : Bool
  /-- In cents. -/
  value : Nat
  forAPurpose : Bool
  revocable : Bool
  companyResolution : Bool
  publicDocument : Bool
  deriving DecidableEq, Repr
def FoundationGift.lawful (g : FoundationGift) (deedAbove : NatCents) : Bool :=
  !g.fromPublicBody && g.donorIdentified && !g.personWithPublicContract && !g.forAPurpose && !g.revocable &&
    (!g.fromLegalPerson || (g.companyResolution && (!g.money || decide (g.value ≤ deedAbove) || g.publicDocument)))

/-- The same company, the same sum: refused by the party, open to its foundation. -/
theorem company_to_foundation : (Gift.mk .legalPerson .money (euros 100000) false false false).kept printedYearlyLimit 0 = 0 ∧
    (FoundationGift.mk true false true false true (euros 100000) false false true false).lawful (euros 120000) = true ∧
    (FoundationGift.mk true false true false true (euros 130000) false false true false).lawful (euros 120000) = false := by decide

/-- What the foundation may take from companies it may not take from a builder in person who works for a town. -/
theorem contractor_in_person_refused (g : FoundationGift) (h : g.personWithPublicContract = true) (l : NatCents) : g.lawful l = false := by simp [FoundationGift.lawful, h]

/-- Money for one project is no gift if the project is of common interest to both, and then it needs a public document whatever its amount, notice within three months and publication.
    [LO:2007:8 art. da-7] «No tendrán la consideración de donaciones, a los solos efectos de esta disposición adicional, las entregas monetarias o patrimoniales llevadas a cabo por una persona física o jurídica para financiar una actividad o un proyecto concreto de la fundación o entidad» «deberán, en todo caso, formalizarse en documento público, comunicarse al Tribunal de Cuentas en el plazo de tres meses desde su aceptación y hacerse públicas» -/
def projectMoneyLawful (commonInterest : Finding) (publicDocument notifiedInTime published : Bool) : Option Bool :=
  if !(publicDocument && notifiedInTime && published) then some false else commonInterest.decide true false

/-- A linked foundation that is not in the register of parties cannot ask for the subsidies meant for such foundations. [LO:2002:6 art. da-4] «que no estén inscritas en el Registro de Partidos Políticos no podrán concurrir a las convocatorias públicas de subvenciones destinadas a fundaciones y entidades vinculadas a partidos políticos» -/
def mayAskSubsidy (inRegisterOfParties : Bool) : Bool := inRegisterOfParties

/-! ## Accounts and the person in charge -/

/-- Accounts reach the Court of Auditors before 30 June: the 29th is the last day by the wording. Then a month for the web page, and fifteen days from the report.
    [LO:2007:8 art. 14] «antes del 30 de junio del año siguiente al que aquellas se refieran» «en el plazo máximo de un mes desde la fecha de envío al Tribunal de Cuentas» «en un plazo máximo de 15 días» -/
def accountsInTime (year : Int) (sent : Date) : Bool := decide (sent < (⟨year + 1, 6, 30⟩ : Date))
theorem thirtieth_is_late : accountsInTime 2026 ⟨2027, 6, 29⟩ = true ∧ accountsInTime 2026 ⟨2027, 6, 30⟩ = false := by decide

/-- Who can be in charge of the money. [LO:2007:8 art. 14-bis] «Estén condenados por sentencia firme a pena privativa de libertad, hasta que se haya cumplido la condena.» «hasta que los antecedentes penales hayan sido cancelados» «cuando se haya dictado auto de apertura de juicio oral» «mientras no haya concluido el período de inhabilitación fijado en la sentencia de calificación del concurso» «No podrán ser responsables de la gestión económico-financiera de un partido político los funcionarios en activo al servicio de la Administración Pública y las demás personas afectadas por una incompatibilidad legal.»
    [LO:2007:8 art. 15] «Los partidos políticos deberán prever un sistema de control interno» -/
structure Treasurer where
  knowledgeOrExperience : Bool
  servingPrisonSentence : Bool
  /-- Final sentence for one of the listed crimes, record not cancelled. -/
  listedRecord : Bool
  /-- Trial opened for a crime that brings disqualification. -/
  onTrial : Bool
  disqualifiedInInsolvency : Bool
  activeOfficialOrIncompatible : Bool
  deriving DecidableEq, Repr
def Treasurer.able (t : Treasurer) : Bool :=
  t.knowledgeOrExperience && !t.servingPrisonSentence && !t.listedRecord && !t.onTrial && !t.disqualifiedInInsolvency && !t.activeOfficialOrIncompatible

/-- Contracts of the party follow instructions of its own, on the web, drawn on publicity and competition. The act does not make a contract void that departs from them. [LO:2007:8 art. da-13] «El partido político deberá aprobar unas instrucciones internas en materia de contratación» «Estas instrucciones deberán publicarse en la página web del partido político.» -/
def procurementInstructionsRequired : Bool := true

/-! ## Infringements and sanctions -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr
def Gravity.rank : Gravity → Nat
  | .minor => 1 | .serious => 2 | .verySerious => 3

/-- Overspending in an election, by its share of the limit; up to one per cent is no infringement.
    [LO:2007:8 art. 17] «en un diez por ciento o más, de los límites de gastos electorales» «en más de un tres y en menos de un diez por ciento» «en más de un uno y hasta un tres por ciento» -/
def overspending (limit spent : Nat) : Option Gravity :=
  let over := 100 * (spent - limit)
  if over ≤ limit then none else if over ≤ 3 * limit then some .minor else if over < 10 * limit then some .serious else some .verySerious

theorem steps_of_overspending : overspending 1000000 1010000 = none ∧ overspending 1000000 1030000 = some .minor ∧
    overspending 1000000 1099999 = some .serious ∧ overspending 1000000 1100000 = some .verySerious := by decide

/-- More spending is never a lighter infringement. -/
theorem worse_when_more (l a b : Nat) (h : a ≤ b) : ((overspending l a).map Gravity.rank).getD 0 ≤ ((overspending l b).map Gravity.rank).getD 0 := by
  unfold overspending
  have : 100 * (a - l) ≤ 100 * (b - l) := by omega
  simp only
  repeat' split
  all_goals simp [Gravity.rank]
  all_goals omega

/-- Years without accounts. [LO:2007:8 art. 17] «El incumplimiento durante dos ejercicios consecutivos o tres alternos de la obligación de presentar las cuentas anuales» «durante un ejercicio o cualquier otra de las obligaciones contables previstas en esta ley, siempre que ello no constituya delito» -/
def missingAccounts (consecutive alternate : Nat) : Option Gravity :=
  if 2 ≤ consecutive ∨ 3 ≤ alternate then some .verySerious else if 1 ≤ consecutive ∨ 1 ≤ alternate then some .serious else none

/-- Limitation, from the day of the act; the opening of the procedure interrupts it.
    [LO:2007:8 art. 17] «Las infracciones muy graves prescribirán a los cinco años, las graves a los tres años y las leves a los dos años.» «El cómputo de estos plazos se iniciará en el momento de la comisión de la infracción.»
    [LO:2007:8 art. 18] «La iniciación del procedimiento sancionador interrumpe la prescripción de las infracciones.» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 2 | .serious => 3 | .verySerious => 5
def timeBarred (g : Gravity) (committed opened : Date) : Bool := decide (civilExpiry committed (.years g.limitationYears) < opened)

theorem graver_lasts_longer (a b : Gravity) (h : a.rank ≤ b.rank) : a.limitationYears ≤ b.limitationYears := by
  cases a <;> cases b <;> simp [Gravity.rank, Gravity.limitationYears] at h ⊢

/-- Fines measured by the sum at stake: from twice to five times. The floors of 50.000, 25.000 and 5.000 euros that stood beside them were annulled by the judgment 69/2024, of 24 April, so a small excess has a small fine.
    [LO:2007:8 art. 17-bis] «una sanción cuyo importe irá del doble al quíntuplo de la cantidad que exceda del límite legalmente permitido, de la cantidad asumida por el tercero o de la cantidad condonada, según proceda» «una multa pecuniaria proporcional del duplo al quíntuplo del exceso de gasto producido» -/
def proportionalFine (stake : NatCents) : NatCents × NatCents := (2 * stake, 5 * stake)

theorem no_floor_any_more : proportionalFine (euros 100) = (euros 200, euros 500) := by decide

/-- FINDING: the very serious class takes in every gift accepted against a requirement of articles 4, 5, 7 and 8, but its sanction is measured by what goes above a limit. A gift within the limit that lacks a form, such as one paid into the wrong account by the party's own fault, has no excess, and since the floor of 50.000 euros is gone the measure gives nothing. For a forbidden donor the whole sum is taken as the excess, the limit being nought.
    [LO:2007:8 art. 17] «La aceptación de donaciones o aportaciones que contravengan las limitaciones o requisitos establecidos en los artículos 4, 5, 7 y 8.» -/
theorem breach_of_form_without_measure : (Gift.mk .person .money (euros 1000) false false false).toGiveBack printedYearlyLimit 0 = 0 ∧ proportionalFine 0 = (0, 0) := by decide

/-- The other sanctions, in cents. [LO:2007:8 art. 17-bis] «una sanción de un mínimo de cincuenta mil euros y un máximo de cien mil euros» «una multa pecuniaria de entre veinticinco mil y cincuenta mil euros más una multa pecuniaria equivalente al cien por ciento del beneficio neto obtenido mediante la realización de las actividades mercantiles» «Para el resto de las infracciones graves, una sanción de un mínimo de diez mil euros y un máximo de cincuenta mil euros.» -/
def accountsVerySerious : NatCents × NatCents := (euros 50000, euros 100000)
def trading (netProfit : NatCents) : NatCents × NatCents := (euros 25000 + netProfit, euros 50000 + netProfit)
def otherSerious : NatCents × NatCents := (euros 10000, euros 50000)

/-- Trading never pays. -/
theorem trading_never_pays (p : NatCents) : p < (trading p).1 := Nat.lt_add_of_pos_left (by decide)

/-- Letters of article 17, and of its sanctions in article 17 bis with the letter each of them names. -/
inductive Letter where
  | two_a | two_b | two_c | three_a | three_b | three_c | three_d | four_a | four_b
  deriving DecidableEq, Repr
inductive Rule where
  | one_a | one_b | one_c | two_a | two_b | three_a | three_b
  deriving DecidableEq, Repr

/-- [LO:2007:8 art. 17-bis] «Por las infracciones previstas en el artículo 17 apartado dos b), una sanción cuyo importe irá del doble al quíntuplo del exceso del gasto producido» «Por la infracción prevista en el artículo 17, apartado tres a), una multa pecuniaria de entre cinco mil y diez mil euros.» «Por la infracción prevista en el artículo 17, apartado tres b), una sanción cuyo importe irá del doble al quíntuplo del exceso del gasto producido» -/
def Rule.names : Rule → Letter
  | .one_a => .two_a | .one_b => .two_b | .one_c => .two_c
  | .two_a => .three_a | .two_b => .two_b
  | .three_a => .three_a | .three_b => .three_b
def allRules : List Rule := [.one_a, .one_b, .one_c, .two_a, .two_b, .three_a, .three_b]

/-- FINDING: the paragraph on minor infringements names the letters of the serious ones. So neither minor infringement, lack of cooperation or overspending of one to three per cent, has a sanction by the wording, while trading has two, from 25.000 euros and from 5.000 euros. By the sense, and the heading of the paragraph, “tres” should read “cuatro”.
    [LO:2007:8 art. 17-bis] «Por la comisión de infracciones leves se impondrán las siguientes sanciones» -/
theorem minor_infringements_without_sanction : (allRules.filter fun r => r.names == .four_a || r.names == .four_b) = [] ∧
    (allRules.filter fun r => r.names == .three_a) = [.two_a, .three_a] := by decide

/-- FINDING: the paragraph on serious infringements names the very serious overspending, letter dos b), which then has two rules. The serious overspending, letter tres b), so has two measures as well: it is one of the other serious infringements, with 10.000 to 50.000 euros, and the paragraph on the minor ones names it with two to five times the excess. Since the judgment of 2024 took the floors away these can lie far apart: an excess of 1.000 euros has 2.000 to 5.000 by the one and at least 10.000 by the other.
    [LO:2007:8 art. 17-bis] «Para el resto de las infracciones graves, una sanción de un mínimo de diez mil euros y un máximo de cincuenta mil euros.» -/
theorem overspending_named_twice : (allRules.filter fun r => r.names == .two_b) = [.one_b, .two_b] ∧ (allRules.filter fun r => r.names == .three_b) = [.three_b] ∧
    (proportionalFine (euros 1000)).2 < otherSerious.1 := by decide

/-- For minor lack of cooperation, if “tres a)” is read as “cuatro a)”. [LO:2007:8 art. 17-bis] «una multa pecuniaria de entre cinco mil y diez mil euros» -/
def nonCooperationIfReadBySense : NatCents × NatCents := (euros 5000, euros 10000)

/-- Procedure: fifteen days for pleas, thirty working days of evidence, six months to notify the decision or the case lapses, save for time lost through the party. An appeal to the Supreme Court stays the sanction by itself.
    [LO:2007:8 art. 18] «indicándole que tiene un plazo de quince días para aportar cuantas alegaciones» «El período probatorio durará treinta días hábiles.» «Si no hubiera sido notificada la resolución en el plazo de seis meses desde la iniciación del procedimiento se producirá la caducidad de este. El transcurso de este plazo quedará interrumpido mientras el procedimiento se encuentre paralizado por causas imputables a los interesados.» «la interposición del recurso suspenderá automáticamente la ejecución de la resolución adoptada por el Tribunal de Cuentas» -/
def lapsed (p : Place) (opened decisionNotified : Date) (stoppedByParty : Bool) : Option Bool :=
  if decisionNotified ≤ adminExpiry p opened (.months 6) then some false else if stoppedByParty then none else some true
def appealStaysSanction : Bool := true

theorem six_months_run_out : lapsed .plain ⟨2026, 2, 2⟩ ⟨2026, 9, 1⟩ false = some true ∧ lapsed .plain ⟨2026, 2, 2⟩ ⟨2026, 7, 31⟩ false = some false := by decide

end SpanishLaw.Public.PoliticalParties
