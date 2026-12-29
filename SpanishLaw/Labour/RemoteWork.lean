import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Remote work

Ley 10/2021: when work away from the workplace is remote work in the sense of the act, the written agreement, going back, costs and equipment.

COVERS L:2021:10 1-3, 5-8, 11, 12, 14, 16-18, da-1, da-2
COVERS L:2011:36 138-bis
COVERS RDLEG:2000:5 7
COVERS RDLEG:2015:2 8
LEFT OUT RDLEG:2000:5 7: all but the missing form of the agreement on remote work; see `LabourSanctions.lean`
LEFT OUT RDLEG:2015:2 8: all but the written form of a contract for work at a distance
LEFT OUT L:2021:10 4, 9, 10, 13, 15, 19, 20: equal treatment, training, promotion, flexible hours by the agreement, safety, collective rights, data
LEFT OUT L:2021:10 8: preferences set by collective agreement
LEFT OUT L:2021:10 16: contents of the assessment of risks
LEFT OUT L:2021:10 dt-1: agreements and collective rules on remote work that existed when the act came in
LEFT OUT L:2021:10 17: rules on the use of digital devices
LEFT OUT L:2021:10 18: the internal policy on disconnection
LEFT OUT L:2011:36 138-bis: hearing and judgment
LEFT OUT L:2011:36 43, 139: everything but the time to sue over remote work
-/

namespace SpanishLaw.Labour.RemoteWork

open SpanishLaw.Core

/-! ## When the act holds -/

/-- Work over a period of reference; minutes worked away from the workplace and in all. -/
structure Work where
  publicAdministration : Bool
  /-- At home or in a place chosen by the employee, and not one fixed by the firm. -/
  placeChosenByEmployee : Bool
  away : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- Whether the act governs. [L:2021:10 art. 1] «Se entenderá que es regular el trabajo a distancia que se preste, en un periodo de referencia de
    tres meses, un mínimo del treinta por ciento de la jornada, o el porcentaje proporcional equivalente en función de la duración del contrato de
    trabajo.» [L:2021:10 art. 2] «esta se presta en el domicilio de la persona trabajadora o en el lugar elegido por esta, durante toda su jornada o
    parte de ella, con carácter regular» [L:2021:10 art. da-1] An agreement may set «un porcentaje o periodo de referencia inferiores a los fijados
    en la presente Ley», so only a lower threshold. [L:2021:10 art. da-2] «no serán de aplicación al personal laboral al servicio de las
    Administraciones Públicas» For contracts of less than three months, `total` covers the contract. -/
def Work.governed (w : Work) (agreementPercent : Option Nat) : Bool :=
  !w.publicAdministration && w.placeChosenByEmployee && decide (0 < w.away) && decide (w.total * min 30 (agreementPercent.getD 30) ≤ 100 * w.away)

/-- More work from home never takes a relation out of the act. -/
theorem more_remote_stays (w : Work) (p : Option Nat) (m : Nat) (h : w.away ≤ m) (k : w.governed p = true) :
    ({ w with away := m }).governed p = true := by
  simp only [Work.governed, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
  refine ⟨⟨k.1.1, by omega⟩, by omega⟩

/-- FINDING: one day a week at home is outside the act, and so outside every guarantee of it: no written agreement on the work at home, no duty of
    the firm in this act to supply the equipment or bear the costs. Two days a week are inside. The threshold does not graduate the rights; it
    switches them. -/
theorem one_day_a_week : (Work.mk false true 480 2400).governed none = false ∧ (Work.mk false true 960 2400).governed none = true ∧
    (Work.mk false true 480 2400).governed (some 20) = true := by decide

/-- Least share of work at the workplace, in per cent. [L:2021:10 art. 3] «En los contratos de trabajo celebrados con menores y en los contratos en
    prácticas y para la formación y el aprendizaje, solo cabrá un acuerdo de trabajo a distancia que garantice, como mínimo, un porcentaje del
    cincuenta por ciento de prestación de servicios presencial, sin perjuicio del desarrollo telemático, en su caso, de la formación teórica
    vinculada a estos últimos.» [L:2021:10 art. da-1] «un porcentaje de trabajo presencial de los contratos formativos diferente al previsto en el
    mismo, siempre que no se celebren con menores de edad» The act still uses the old names of the training contracts; reading adopted: it means
    those of today. -/
def leastPresence (minor training : Bool) (agreement : Option Nat) : Nat :=
  if minor then 50 else if training then agreement.getD 50 else 0

/-- For a minor in training no agreement lowers the half. -/
theorem minor_half (t : Bool) (a : Option Nat) : leastPresence true t a = 50 := rfl

/-! ## The agreement -/

/-- What the agreement must contain. [L:2021:10 art. 7] «Será contenido mínimo obligatorio del acuerdo de trabajo a distancia, sin perjuicio de la
    regulación recogida al respecto en los convenios o acuerdos colectivos, el siguiente:» -/
inductive Clause where
  /-- [L:2021:10 art. 7] «Inventario de los medios, equipos y herramientas que exige el desarrollo del trabajo a distancia concertado» -/
  | inventory
  /-- [L:2021:10 art. 7] «Enumeración de los gastos que pudiera tener la persona trabajadora por el hecho de prestar servicios a distancia, así como
      forma de cuantificación de la compensación que obligatoriamente debe abonar la empresa» -/
  | costs
  | hoursAndAvailability
  /-- [L:2021:10 art. 7] «Porcentaje y distribución entre trabajo presencial y trabajo a distancia, en su caso.» -/
  | shareOfPresence
  | workplaceOfReference
  | placeChosen
  /-- [L:2021:10 art. 7] «Duración de plazos de preaviso para el ejercicio de las situaciones de reversibilidad, en su caso.» -/
  | noticeForReturn
  | control | technicalTrouble | dataProtection | informationSecurity | duration
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.inventory, .costs, .hoursAndAvailability, .shareOfPresence, .workplaceOfReference, .placeChosen, .noticeForReturn, .control, .technicalTrouble,
   .dataProtection, .informationSecurity, .duration]

/-- Clauses needed only where they have an object. -/
def Clause.whereItApplies : Clause → Bool
  | .shareOfPresence | .noticeForReturn => true
  | _ => false

def missing (present : List Clause) : List Clause := Clause.all.filter (fun c => !present.contains c && !c.whereItApplies)

/-- Whether work at a distance rests on a valid agreement on `begins`. [L:2021:10 art. 6] «El acuerdo de trabajo a distancia deberá realizarse por
    escrito. Este acuerdo podrá estar incorporado al contrato de trabajo inicial o realizarse en un momento posterior, pero en todo caso deberá
    formalizarse antes de que se inicie el trabajo a distancia.» [L:2021:10 art. 5] «El trabajo a distancia será voluntario para la persona
    trabajadora y para la empleadora y requerirá la firma del acuerdo» «sin que pueda ser impuesto en aplicación del artículo 41 del Estatuto de los
    Trabajadores, todo ello sin perjuicio del derecho al trabajo a distancia que pueda reconocer la legislación o la negociación colectiva» What the
    lack of the agreement leads to: `lackOfAgreement`. `none`: signed on the very day on which the work at a distance begins, where only the hour
    tells which came first. -/
def inOrder (signed : Option Date) (written : Bool) (begins : Date) (present : List Clause) : Option Bool :=
  if !written || !(missing present).isEmpty then some false
  else match signed with
    | some d => if d < begins then some true else if begins < d then some false else none
    | none => some false

/-- What follows when the agreement is late, unwritten or incomplete, so far as a text says it. -/
structure LackOfAgreement where
  /-- A serious breach of the employer. [RDLEG:2000:5 art. 7] «no formalizar el acuerdo de trabajo a distancia en los términos y con los requisitos legal y convencionalmente previstos» -/
  seriousBreach : Bool
  /-- The contract of work counts as open-ended and full-time until the contrary is proved. [RDLEG:2015:2 art. 8] «Deberán constar igualmente por escrito los contratos de trabajo […] de los trabajadores que trabajen a
      distancia» «De no observarse la exigencia de forma escrita, el contrato de trabajo se presumirá celebrado por tiempo indefinido y a jornada completa, salvo prueba en contrario» -/
  presumedOpenEndedFullTime : Bool
  /-- The work at a distance was unlawful for the worker, or the late agreement void: `none`, no text says it. -/
  agreementVoid : Option Bool
  deriving DecidableEq, Repr

/-- The consequence, for work that the act governs (`Work.governed`); `none` if the dates do not tell whether the agreement was in order (`inOrder`). `contractWritten`: the contract of work itself is in writing. Two different papers: the agreement on remote work, which may
    be part of the contract or not, and the contract. The act on remote work has no sanction of its own for the delay; the duties on equipment and costs do not hang on the paper: [L:2021:10 art. 11] «tendrán derecho a la dotación y mantenimiento adecuado por parte
    de la empresa de todos los medios, equipos y herramientas necesarios» [L:2021:10 art. 12] «El desarrollo del trabajo a distancia deberá ser sufragado o compensado por la empresa»
    Reading adopted: an agreement signed after the start is not formalised in the terms of the act, since art. 6 wants it before in every case; signing late ends the breach for the future only. -/
def lackOfAgreement (signed : Option Date) (written : Bool) (begins : Date) (present : List Clause) (contractWritten : Bool) : Option LackOfAgreement :=
  (inOrder signed written begins present).map fun ok => ⟨!ok, !contractWritten, if ok then some false else none⟩

/-- FINDING: the act orders that the agreement be made before the start in every case, and no text says whether one signed a week late binds; the only consequence written down is the fine on the employer. -/
theorem late_agreement_only_fined :
    lackOfAgreement (some ⟨2027, 3, 8⟩) true ⟨2027, 3, 1⟩ Clause.all true = some ⟨true, false, none⟩ ∧
    lackOfAgreement (some ⟨2027, 2, 26⟩) true ⟨2027, 3, 1⟩ Clause.all true = some ⟨false, false, some false⟩ ∧ lackOfAgreement none false ⟨2027, 3, 1⟩ [] false = some ⟨true, true, none⟩ := by decide

/-- An agreement signed the day before is good, one of the day after is late; on the day itself the date does not decide. -/
theorem signed_in_time :
    [Date.mk 2027 2 28, ⟨2027, 3, 1⟩, ⟨2027, 3, 2⟩].map (fun d => inOrder (some d) true ⟨2027, 3, 1⟩ Clause.all) =
      [some true, none, some false] := by decide

/-- Changes too need both and writing before they take effect. [L:2021:10 art. 8] «La modificación de las condiciones establecidas en el acuerdo de
    trabajo a distancia, incluido el porcentaje de presencialidad, deberá ser objeto de acuerdo entre la empresa y la persona trabajadora,
    formalizándose por escrito con carácter previo a su aplicación.» -/
def changeBinds (bothAgree writtenBefore : Bool) : Bool := bothAgree && writtenBefore

/-- Last day for the copy to the representatives. [L:2021:10 art. 6] «en un plazo no superior a diez días desde su formalización» -/
def copyBy (signed : Date) : Date := civilExpiry signed (.days 10)

/-! ## Refusing and going back -/

/-- What an employee does or suffers. -/
inductive Event where
  | refusesRemoteWork
  | returnsToWorkplace
  /-- Difficulties due only to the change to remote work. -/
  | difficultiesFromTheChange
  | other
  deriving DecidableEq, Repr

/-- Whether it can be a ground to end the contract or to change its terms. [L:2021:10 art. 5] «La negativa de la persona trabajadora a trabajar a
    distancia, el ejercicio de la reversibilidad al trabajo presencial y las dificultades para el desarrollo adecuado de la actividad laboral a
    distancia que estén exclusivamente relacionadas con el cambio de una prestación presencial a otra que incluya trabajo a distancia, no serán
    causas justificativas de la extinción de la relación laboral ni de la modificación sustancial de las condiciones de trabajo.» `none`: this act
    does not decide. -/
def Event.isGround : Event → Option Bool
  | .other => none
  | _ => some false

/-- Whether a party can go back to work at the workplace on its own. [L:2021:10 art. 5] «La decisión de trabajar a distancia desde una modalidad de
    trabajo presencial será reversible para la empresa y la persona trabajadora. El ejercicio de esta reversibilidad podrá ejercerse en los términos
    establecidos en la negociación colectiva o, en su defecto, en los fijados en el acuerdo de trabajo a distancia» [L:2021:10 art. 8] For those who
    worked at a distance from the beginning only «tendrán prioridad para ocupar puestos de trabajo que se realizan total o parcialmente de manera
    presencial», if for all their hours. -/
def reversible (beganAtWorkplace : Bool) : Bool := beganAtWorkplace

/-- Last day to sue over access, return or change. [L:2011:36 art. 138-bis] «La persona trabajadora dispondrá de un plazo de veinte días hábiles, a
    partir de que la empresa le comunique su negativa o su disconformidad con la propuesta realizada por la persona trabajadora, para presentar
    demanda ante el Juzgado de lo Social.» August and the turn of the year count only in the matters that art. 43.4 lists: [L:2011:36 art. 43]
    «serán inhábiles, salvo en las modalidades procesales de despido» and others, among them «derechos de conciliación de la vida personal, familiar
    y laboral del artículo 139», but not art. 138 bis. Claims for reasons of care go that way: [L:2011:36 art. 138-bis] «se regirá por el
    procedimiento establecido en el artículo 139», with the same twenty days: [L:2011:36 art. 139] «El trabajador dispondrá de un plazo de veinte
    días, a partir de que el empresario le comunique su negativa o su disconformidad» -/
def sueBy (p : Place) (careReasons : Bool) (refused : Date) : Date := courtDaysExpiry p careReasons refused 20

/-- A refusal of 26 July 2027: until 23 August if the reason is care, else until 22 September, for August does not count. -/
theorem august_example : sueBy .plain true ⟨2027, 7, 26⟩ = ⟨2027, 8, 23⟩ ∧ sueBy .plain false ⟨2027, 7, 26⟩ = ⟨2027, 9, 22⟩ := by decide +kernel

/-! ## Costs, equipment, home -/

/-- What the firm owes for costs. [L:2021:10 art. 12] «El desarrollo del trabajo a distancia deberá ser sufragado o compensado por la empresa, y no
    podrá suponer la asunción por parte de la persona trabajadora de gastos relacionados con los equipos, herramientas y medios vinculados al
    desarrollo de su actividad laboral.» [L:2021:10 art. 11] «la dotación y mantenimiento adecuado por parte de la empresa de todos los medios,
    equipos y herramientas necesarios» How they are measured is for the agreement. -/
def compensationOwed (costs alreadyPaid : NatCents) : NatCents := costs - alreadyPaid

/-- A clause that leaves part of the costs with the employee changes nothing. -/
theorem costs_stay_with_the_firm (costs paid : NatCents) (h : paid ≤ costs) : paid + compensationOwed costs paid = costs := by
  unfold compensationOwed; exact Nat.add_sub_cancel' h

inductive Demand where
  /-- [L:2021:10 art. 17] «La empresa no podrá exigir la instalación de programas o aplicaciones en dispositivos propiedad de la persona trabajadora,
      ni la utilización de estos dispositivos en el desarrollo del trabajo a distancia.» -/
  | installOnOwnDevice | useOwnDevice
  /-- [L:2021:10 art. 16] «La referida visita requerirá, en cualquier caso, el permiso de la persona trabajadora, de tratarse de su domicilio o del
      de una tercera persona física.» -/
  | safetyVisitAtHome
  /-- [L:2021:10 art. 18] «tienen derecho a la desconexión digital fuera de su horario de trabajo» -/
  | connectOutOfHours
  /-- [L:2021:10 art. 14] «deberá reflejar fielmente el tiempo que la persona trabajadora que realiza trabajo a distancia dedica a la actividad
      laboral, sin perjuicio de la flexibilidad horaria, y deberá incluir, entre otros, el momento de inicio y finalización de la jornada» -/
  | registerHours
  deriving DecidableEq, Repr

/-- Whether the firm can require it against the employee's will. An agreement on disconnection may shape exceptional circumstances:
    [L:2021:10 art. da-1] «las posibles circunstancias extraordinarias de modulación del derecho a la desconexión». -/
def Demand.enforceable (d : Demand) (agreedException : Bool) : Bool :=
  match d with
  | .registerHours => true
  | .connectOutOfHours => agreedException
  | _ => false

/-- An agreement that says nothing on the costs is incomplete, one without a notice for the return is not by that alone. A copy of the paper signed
    on 20 January 2027 is due by the 30th. -/
theorem agreement_example :
    missing (Clause.all.filter (· ≠ .costs)) = [.costs] ∧ missing (Clause.all.filter (· ≠ .noticeForReturn)) = [] ∧
    copyBy ⟨2027, 1, 20⟩ = ⟨2027, 1, 30⟩ := by decide

end SpanishLaw.Labour.RemoteWork
