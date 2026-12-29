import SpanishLaw.Civil.Associations

/-!
# Statutes and deed of an association; pay of its board

What the statutes must and may contain, the deed of foundation, the powers of the board, and when the members of the board may be paid: in any association, in one of public utility, under the tax regime of
entities without profit. The rest of the act is in `Civil/Associations.lean`. Parties, unions, churches, sports federations, consumers' associations and others with an act of their own are outside: [LO:2002:1 art. 1] «Se regirán por su legislación específica».

COVERS LO:2002:1 1, 6, 7, 11, 12, 32
COVERS L:2002:49 2, 3
LEFT OUT LO:2002:1 7: names of the headings for associations of one region, which follow the act of the region
LEFT OUT LO:2002:1 11, 12: assembly and majorities, see `Civil/Associations.lean`
LEFT OUT LO:2002:1 32: federations; the list of aims of general interest
LEFT OUT LO:2002:1 1: associations for religious ends alone
LEFT OUT L:2002:49 2, 3: other entities, among them organisations for development, which must also be associations of public utility or foundations; the conditions of the tax regime that do not concern the statutes or the pay of the board (seventy per cent of the income for the aims, accounts, register)
-/

namespace SpanishLaw.Civil.AssociationStatutes

open SpanishLaw.Core

/-! ## Deed and statutes -/

/-- The headings that the statutes must have, in the order of the letters a to k.
    [LO:2002:1 art. 7] «a) La denominación. b) El domicilio, así como el ámbito territorial en que haya de realizar principalmente sus actividades. c) La duración, cuando la asociación no se constituya por tiempo indefinido. d) Los fines y actividades de la asociación, descritos de forma precisa. e) Los requisitos y modalidades de admisión y baja, sanción y separación de los asociados y, en su caso, las clases de éstos.»
    «f) Los derechos y obligaciones de los asociados» «g) Los criterios que garanticen el funcionamiento democrático de la asociación. h) Los órganos de gobierno y representación, su composición, reglas y procedimientos para la elección y sustitución de sus miembros, sus atribuciones, duración de los cargos, causas de su cese, la forma de deliberar, adoptar y ejecutar sus acuerdos»
    «i) El régimen de administración, contabilidad y documentación, así como la fecha de cierre del ejercicio asociativo. j) El patrimonio inicial y los recursos económicos de los que se podrá hacer uso. k) Causas de disolución y destino del patrimonio en tal supuesto, que no podrá desvirtuar el carácter no lucrativo de la entidad.» -/
inductive Heading where
  | name | seatAndTerritory | duration | aimsAndActivities | admissionAndExpulsion | rightsAndDuties | democraticWorking | organs | accountsAndYearEnd | assetsAndMeans | endAndUseOfAssets
  deriving DecidableEq, Repr

/-- Whether a heading is needed. `unlimited`: founded without a fixed end. `nationwide`: letter i does not hold for the associations that work mainly in one region, since its general reach was annulled (`Associations.Rule`); there the act of the region says it. -/
def Heading.needed (unlimited nationwide : Bool) : Heading → Bool
  | .duration => !unlimited
  | .accountsAndYearEnd => nationwide
  | _ => true

def allHeadings : List Heading := [.name, .seatAndTerritory, .duration, .aimsAndActivities, .admissionAndExpulsion, .rightsAndDuties, .democraticWorking, .organs, .accountsAndYearEnd, .assetsAndMeans, .endAndUseOfAssets]

/-- Headings that a draft lacks. -/
def missing (unlimited nationwide : Bool) (draft : List Heading) : List Heading := allHeadings.filter fun h => h.needed unlimited nationwide && !draft.contains h

/-- A nationwide association for an unlimited time needs ten of the eleven headings; a draft that says nothing on its end lacks the last. -/
theorem ten_headings : (missing true true []).length = 10 ∧ (missing false true []).length = 11 ∧ missing true true (allHeadings.dropLast) = [.endAndUseOfAssets] := by decide

/-- Whether the assets left at the end may go to the members. [LO:2002:1 art. 7] «no podrá desvirtuar el carácter no lucrativo de la entidad» Reading adopted: so they may not, as the profit may not (`Associations.profitForMembers`). -/
def assetsToMembersAtEnd : Bool := false

/-- To whom the statutes send the assets at the end. -/
inductive AssetsTo where
  /-- All to entities that can receive privileged gifts (*entidades beneficiarias del mecenazgo*) or to public entities, other than foundations, with aims of general interest. -/
  | patronageOrPublicEntities
  /-- Back to those who gave them, or their heirs. -/
  | backToGivers
  /-- To another entity without profit, or left to the assembly. -/
  | otherOrOpen
  /-- The statutes do not say. -/
  | silent
  deriving DecidableEq, Repr

/-- Whether this term leaves the tax regime of entities without profit open; the association must also be of public utility (`Pay.fitsTaxRegime`).
    [L:2002:49 art. 3] «Que, en caso de disolución, su patrimonio se destine en su totalidad a alguna de las entidades consideradas como entidades beneficiarias del mecenazgo a los efectos previstos en los artículos 16 a 25, ambos inclusive, de esta Ley, o a entidades públicas de naturaleza no fundacional que persigan fines de interés general, y esta circunstancia esté expresamente contemplada en el negocio fundacional o en los estatutos de la entidad disuelta»
    «En ningún caso tendrán la condición de entidades sin fines lucrativos, a efectos de esta Ley, aquellas entidades cuyo régimen jurídico permita, en los supuestos de extinción, la reversión de su patrimonio al aportante del mismo o a sus herederos o legatarios, salvo que la reversión esté prevista en favor de alguna entidad beneficiaria del mecenazgo» -/
def AssetsTo.fitsTaxRegime (a : AssetsTo) : Bool := a == .patronageOrPublicEntities

/-- Statutes that are good for the act on associations can shut the association out of the tax regime: a term that sends the assets to *another non-profit entity* is lawful and not enough. -/
theorem lawful_and_not_enough : AssetsTo.otherOrOpen.fitsTaxRegime = false ∧ AssetsTo.patronageOrPublicEntities.fitsTaxRegime = true := by decide

/-- What else the statutes may contain: anything lawful. [LO:2002:1 art. 7] «podrán contener cualesquiera otras disposiciones y condiciones lícitas que los promotores consideren convenientes, siempre que no se opongan a las leyes ni contradigan los principios configuradores de la asociación» Among them, by letter e: «Podrán incluir también las consecuencias del impago de las cuotas por parte de los asociados.» -/
def furtherClauseStands (againstLaw againstPrinciples : Bool) : Bool := !againstLaw && !againstPrinciples

/-- A member who does not pay can lose his membership without more only if the statutes say so: reading adopted, since the consequences of unpaid fees are an optional content. Without the clause the general way of sanctions is left, with hearing and reasons (`Associations.sanctionFormOk`). `none`: the act names no consequence. -/
def consequenceOfUnpaidFees (inStatutes : Option String) : Option String := inStatutes
/-- FINDING: without a clause in the statutes the act names no consequence of unpaid fees. -/
theorem unpaid_fees_without_clause : consequenceOfUnpaidFees none = none := rfl

/-- The deed of foundation. [LO:2002:1 art. 6] «El nombre y apellidos de los promotores de la asociación si son personas físicas, la denominación o razón social si son personas jurídicas, y, en ambos casos, la nacionalidad y el domicilio.» «La voluntad de los promotores de constituir una asociación, los pactos que, en su caso, hubiesen establecido y la denominación de ésta.» «Los Estatutos aprobados» «Lugar y fecha de otorgamiento del acta, y firma de los promotores» «La designación de los integrantes de los órganos provisionales de gobierno.»
    With it: «una certificación del acuerdo válidamente adoptado por el órgano competente» for legal persons, «la acreditación de su identidad» for natural ones. -/
structure Deed where
  foundersIdentified : Bool
  willAndName : Bool
  statutesApproved : Bool
  placeDateSignatures : Bool
  provisionalBoard : Bool
  /-- Identity papers, and the certified resolution of each founder that is a legal person. -/
  papersAttached : Bool
  deriving DecidableEq, Repr
def Deed.complete (d : Deed) : Bool := d.foundersIdentified && d.willAndName && d.statutesApproved && d.placeDateSignatures && d.provisionalBoard && d.papersAttached

/-- Powers of the board if the statutes are silent. [LO:2002:1 art. 12] «se extenderán, con carácter general, a todos los actos propios de las finalidades de la asociación, siempre que no requieran, conforme a los Estatutos, autorización expresa de la Asamblea General» -/
def boardMayAct (withinAims statutesWantAssembly assemblyAuthorised : Bool) : Bool := withinAims && (!statutesWantAssembly || assemblyAuthorised)

/-! ## Pay of the board -/

/-- What a member of the board is paid for. -/
inductive PaidFor where
  /-- The office itself. -/
  | office
  /-- Other services to the association, as an employee or otherwise. -/
  | otherServices
  /-- Costs that he had and can show. -/
  | costs
  deriving DecidableEq, Repr

/-- How the pay is founded. -/
structure Pay where
  paidFor : PaidFor
  inStatutes : Bool
  /-- It stands in the yearly accounts that the assembly approved. -/
  inApprovedAccounts : Bool
  fromPublicMoney : Bool
  /-- *Adecuada*: assessment. -/
  adequate : Finding
  deriving DecidableEq, Repr

/-- Whether an ordinary association may pay. The office is free unless the statutes say that it can be paid: [LO:2002:1 art. 11] «En el caso de que los miembros de los órganos de representación puedan recibir retribuciones en función del cargo, deberán constar en los Estatutos y en las cuentas anuales aprobadas en asamblea.»
    The resolution on the pay needs more than half of those present if the statutes set no other majority (`Associations.Vote.carried`, `.payOfBoard`). On other services and on costs the act is silent for an ordinary association; nothing forbids them. -/
def Pay.lawful (p : Pay) : Bool :=
  match p.paidFor with
  | .office => p.inStatutes && p.inApprovedAccounts
  | .otherServices | .costs => true

/-- Whether the pay leaves the way to the declaration of public utility open. [LO:2002:1 art. 32] «Que los miembros de los órganos de representación que perciban retribuciones no lo hagan con cargo a fondos y subvenciones públicas. No obstante lo dispuesto en el párrafo anterior, y en los términos y condiciones que se determinen en los Estatutos, los mismos podrán recibir una retribución adecuada por la realización de servicios diferentes a las funciones que les corresponden como miembros del órgano de representación.»
    Reading adopted: for other services public money may be used, since that sentence is an exception to the one before. `none`: nobody has assessed whether the pay is adequate. -/
def Pay.fitsPublicUtility (p : Pay) : Option Bool :=
  match p.paidFor with
  | .office => some (p.lawful && !p.fromPublicMoney)
  | .otherServices => if p.inStatutes then p.adequate.decide true false else some false
  | .costs => some true

/-- Whether it leaves the tax regime of entities without profit open to an association; `publicUtility`: declared so. That regime wants the office to be free: [L:2002:49 art. 3] «Que los cargos de patrono, representante estatutario y miembro del órgano de gobierno sean gratuitos, sin perjuicio del derecho a ser reembolsados de los gastos debidamente justificados que el desempeño de su función les ocasione, sin que las cantidades percibidas por este concepto puedan exceder de los límites previstos en la normativa del Impuesto sobre la Renta de las Personas Físicas para ser consideradas dietas exceptuadas de gravamen.»
    «respetará el régimen específico establecido para aquellas asociaciones que, de acuerdo con la Ley Orgánica 1/2002, de 22 de marzo, reguladora del Derecho de Asociación, hayan sido declaradas de utilidad pública» «podrán percibir de la entidad retribuciones por la prestación de servicios» «siempre que se cumplan las condiciones previstas en las normas por las que se rige la entidad. Tales personas no podrán participar en los resultados económicos de la entidad»
    Reading adopted: respect for the rules on public utility means that pay for the office which these allow does no harm here either.
    `costsWithinLimit`: within the amounts that the income tax leaves free. That regime is open only to associations declared of public utility: [L:2002:49 art. 2] «Las asociaciones declaradas de utilidad pública.» Federations and associations of entities without profit are another case, not here. -/
def Pay.fitsTaxRegime (p : Pay) (publicUtility costsWithinLimit : Bool) : Option Bool :=
  if !publicUtility then some false
  else match p.paidFor with
    | .costs => some costsWithinLimit
    | _ => p.fitsPublicUtility

/-- Three hundred euros a month for the president. Without a word in the statutes: unlawful. With it and in the approved accounts: lawful, and out of members' fees no bar to public utility; out of a grant it is one. -/
theorem president_examples :
    let p : Pay := ⟨.office, true, true, false, .unassessed⟩
    ({ p with inStatutes := false } : Pay).lawful = false ∧ ({ p with inApprovedAccounts := false } : Pay).lawful = false ∧ p.lawful = true ∧ p.fitsPublicUtility = some true ∧
    ({ p with fromPublicMoney := true } : Pay).lawful = true ∧ ({ p with fromPublicMoney := true } : Pay).fitsPublicUtility = some false := by decide

/-- FINDING: for an ordinary association the act wants pay for the office in the statutes, but says nothing of pay for other services to the same persons; only who seeks public utility must have terms for these in the statutes. A salary as manager for the president of an ordinary association meets no rule of the act but the general one against sharing out profit. -/
theorem other_services_unregulated (p : Pay) (h : p.paidFor = .otherServices) : p.lawful = true ∧ (p.inStatutes = false → p.fitsPublicUtility = some false) := by
  refine ⟨by simp [Pay.lawful, h], ?_⟩
  intro k; simp [Pay.fitsPublicUtility, h, k]

end SpanishLaw.Civil.AssociationStatutes
