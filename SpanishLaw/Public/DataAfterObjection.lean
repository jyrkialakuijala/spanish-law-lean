import SpanishLaw.Core.OpenTexture
import SpanishLaw.Public.DataProtection

/-!
# What may be kept of somebody who said no: objection, erasure, exclusion lists, credit profiles

After an objection to advertising or an erasure: which data stay, for what, and how; the exclusion lists (*sistemas de exclusión publicitaria*): who may run them, what they
hold, when they must be consulted; credit files joined with other data. The rest of the act is in `Public/DataProtection`, calls are in `Public/CommercialCalls`.

COVERS LO:2018:3 15, 20, 23, 32
LEFT OUT LO:2018:3 15: the grounds for erasure, which stand in article 17 of the EU regulation
LEFT OUT LO:2018:3 20: the conditions for the entry of a debt and its five years (`Public/DataProtection`)
LEFT OUT LO:2018:3 23: the measures that a decree is still to set for the lists
-/

namespace SpanishLaw.Public.DataAfterObjection

open SpanishLaw.Core
open SpanishLaw.Public.DataProtection (BlockedUse mayUseBlocked marketingNotBarred)

/-! ## The sender's own list of objections -/

/-- Why the data are to go. -/
inductive Ground where
  /-- Objection to direct marketing (article 21.2 of the EU regulation). -/
  | objectionToMarketing
  /-- Any other ground of erasure: consent withdrawn, data no longer needed, unlawful processing. -/
  | other
  deriving DecidableEq, Repr

/-- What the sender holds on the person. -/
inductive Item where
  /-- Needed to know him again: the name, the number or the address to which nothing may be sent. -/
  | neededToRecognise
  /-- Purchases, interests, profile. -/
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the item may stay in use after the erasure, so as not to write to him again. It is a leave and no duty. For the aim of not writing to him; what a contract still running or another ground lets the firm keep is not decided here.
[LO:2018:3 art. 15] «Cuando la supresión derive del ejercicio del derecho de oposición con arreglo al artículo 21.2 del Reglamento (UE) 2016/679, el responsable podrá conservar los datos identificativos del afectado necesarios con el fin de impedir tratamientos futuros para fines de mercadotecnia directa.»
For the other grounds this article gives no leave; whether another rule does is not decided: `none`. -/
def mayKeep (g : Ground) (i : Item) : Option Bool :=
  match g, i with
  | .objectionToMarketing, .neededToRecognise => some true
  | .objectionToMarketing, .anythingElse => some false
  | .other, _ => none

/-- For what the kept item may be used. [LO:2018:3 art. 15] «con el fin de impedir tratamientos futuros para fines de mercadotecnia directa.» -/
inductive KeptUse where
  | suppressingMessages | newOffer | sellingTheList
  deriving DecidableEq, Repr
def KeptUse.lawful (u : KeptUse) : Bool := u == .suppressingMessages

/-- For how long: no text gives an end, so the function gives none. -/
def keepObjectionUntil (_objected : Date) : Option Date := none

/-- FINDING: a sender who erases everything on request can no longer know whom not to call. The act solves it for the objection to marketing alone; for one who asks only for erasure, on another ground, it says nothing. -/
theorem recognise_only_after_objection :
    mayKeep .objectionToMarketing .neededToRecognise = some true ∧ mayKeep .other .neededToRecognise = none := by decide

/-! ## Exclusion lists -/

/-- Who sets up a list. -/
inductive Keeper where
  /-- Association or body that represents categories of controllers (article 40.2 of the EU regulation). `highlyRepresentative`: a finding. -/
  | association (highlyRepresentative : Finding)
  | singleCompany
  deriving DecidableEq, Repr

/-- Whether this keeper may run a list for others. Since 28 December 2025 only representative associations may.
[LO:2018:3 art. 23] «podrán crearse sistemas de información, generales o sectoriales, por parte de las asociaciones y organismos a los que se refiere el apartado 2 del artículo 40 del Reglamento (UE) 2016/679» «que cuenten con una alta representatividad en los que solo se incluirán los datos imprescindibles para identificar a los afectados.» READING: who is not named may not. For lists that others had set up before that day there is no transitional rule, and they are not decided here.
A single company keeps its own objections under `mayKeep`. -/
def Keeper.mayRunList : Keeper → Option Bool
  | .association f => f.decide true false
  | .singleCompany => some false

/-- What a list may hold, besides the preference which firms may write. [LO:2018:3 art. 23] «solo se incluirán los datos imprescindibles para identificar a los afectados. Estos sistemas también podrán incluir servicios de preferencia, mediante los cuales los afectados limiten la recepción de comunicaciones comerciales a las procedentes de determinadas empresas.» -/
inductive ListItem where
  | indispensableToIdentify
  | preferenceForFirms
  | reasonOfTheObjection
  | incomeOrInterests
  deriving DecidableEq, Repr
def ListItem.allowed : ListItem → Bool
  | .indispensableToIdentify | .preferenceForFirms => true
  | _ => false

/-- Consent of the person is not asked for: he put himself on it. [LO:2018:3 art. 23] «Será lícito el tratamiento de datos personales que tenga por objeto evitar el envío de comunicaciones comerciales a quienes hubiesen manifestado su negativa u oposición a recibirlas.» The keeper tells the authority, which publishes the list of lists: «comunicarán a la autoridad de control competente su creación, su carácter general o sectorial, así como el modo en que los afectados pueden incorporarse a los mismos» -/
def listInOrder (k : Keeper) (toldAuthority : Bool) (items : List ListItem) : Option Bool :=
  k.mayRunList.map fun b => b && toldAuthority && items.all ListItem.allowed

/-- The state of a person before a message. -/
structure Person where
  /-- He consented to messages of this sender. -/
  consentedToSender : Bool
  /-- He objected to this sender himself. -/
  objectedToSender : Bool
  /-- He stands on a list that the authority has published. -/
  onPublishedList : Bool
  /-- He stands there but let this sender through (*servicio de preferencia*). -/
  letsThisSenderThrough : Bool
  deriving DecidableEq, Repr

/-- Whether the exclusion lists leave the way free. `consulted`: the sender looked at the published lists beforehand. An own objection to the sender counts always, whatever the earlier consent.
[LO:2018:3 art. 23] «deberán previamente consultar los sistemas de exclusión publicitaria que pudieran afectar a su actuación, excluyendo del tratamiento los datos de los afectados que hubieran manifestado su oposición o negativa al mismo.» «para considerar cumplida la obligación anterior será suficiente la consulta de los sistemas de exclusión incluidos en la relación publicada por la autoridad de control competente.» «No será necesario realizar la consulta a la que se refiere el párrafo anterior cuando el afectado hubiera prestado, conforme a lo dispuesto en esta ley orgánica, su consentimiento para recibir la comunicación a quien pretenda realizarla.» -/
def listsLeaveFree (p : Person) (consulted : Bool) : Bool :=
  !p.objectedToSender && marketingNotBarred p.consentedToSender consulted (p.onPublishedList && !p.letsThisSenderThrough)

/-- What the firm answers to somebody who wants no more advertising: not only that it stops, but also which lists exist. [LO:2018:3 art. 23] «este deberá informarle de los sistemas de exclusión publicitaria existentes, pudiendo remitirse a la información publicada por la autoridad de control competente.» -/
def answerInOrder (stopsOwnMessages toldOfLists referredToPublishedInformation : Bool) : Bool :=
  stopsOwnMessages && (toldOfLists || referredToPublishedInformation)

/-- A list that the authority did not publish binds nobody who looked at the published ones. -/
theorem unpublished_list_no_fault (p : Person) (h : p.objectedToSender = false) (hl : p.onPublishedList = false) : listsLeaveFree p true = true := by
  simp [listsLeaveFree, marketingNotBarred, h, hl]

/-- Who neither had consent nor looked is at fault even if the person is on no list. -/
theorem looking_is_a_duty (p : Person) (hc : p.consentedToSender = false) : listsLeaveFree p false = false := by
  simp [listsLeaveFree, marketingNotBarred, hc]

/-- Consent goes before the list, but not before an objection to the sender himself. -/
theorem consent_beats_list_not_objection (l t c : Bool) :
    listsLeaveFree ⟨true, false, l, t⟩ c = true ∧ listsLeaveFree ⟨true, true, l, t⟩ c = false := by
  constructor <;> simp [listsLeaveFree, marketingNotBarred]

/-! ## Blocking when the system cannot block -/

/-- How data that are erased or corrected are put aside. -/
inductive PuttingAside where
  /-- Marked and closed in the system itself. -/
  | blocked
  /-- Copied out safely, with proof of the day, of authenticity and that nothing was changed. -/
  | secureCopy
  /-- Hidden from the staff only. -/
  | hidden
  deriving DecidableEq, Repr

/-- In either form the data stay closed to everybody, [LO:2018:3 art. 32] «excepto para la puesta a disposición de los datos a los jueces y tribunales, el Ministerio Fiscal o las Administraciones Públicas competentes, en particular de las autoridades de protección de datos, para la exigencia de posibles responsabilidades derivadas del tratamiento y solo por el plazo de prescripción de las mismas.» Then they are destroyed.
[LO:2018:3 art. 32] «Cuando para el cumplimiento de esta obligación, la configuración del sistema de información no permita el bloqueo o se requiera una adaptación que implique un esfuerzo desproporcionado, se procederá a un copiado seguro de la información de modo que conste evidencia digital, o de otra naturaleza, que permita acreditar la autenticidad de la misma, la fecha del bloqueo y la no manipulación de los datos durante el mismo.» -/
def PuttingAside.enough (w : PuttingAside) (systemCannotBlock disproportionateEffort : Bool) : Bool :=
  match w with
  | .blocked => true
  | .secureCopy => systemCannotBlock || disproportionateEffort
  | .hidden => false

/-- Whether the authority may free a controller from blocking. `highRiskInKeeping`: a high risk by the nature of the data or the very great number of persons. [LO:2018:3 art. 32] «podrán fijar excepciones a la obligación de bloqueo establecida en este artículo, en los supuestos en que, atendida la naturaleza de los datos o el hecho de que se refieran a un número particularmente elevado de afectados, su mera conservación, incluso bloqueados, pudiera generar un riesgo elevado para los derechos de los afectados, así como en aquellos casos en los que la conservación de los datos bloqueados pudiera implicar un coste desproporcionado para el responsable del tratamiento.» The firm cannot give itself the exception. -/
def authorityMayExcept (highRiskInKeeping disproportionateCost : Bool) : Bool := highRiskInKeeping || disproportionateCost

/-- FINDING: the act keeps two different things after an objection. Blocked data may not be used even to avoid a new message, for they serve only courts and authorities; the data of article 15.2 may. A firm that blocks all must keep the identifying ones apart. -/
theorem blocked_is_not_suppression_list :
    mayUseBlocked .marketing = false ∧ mayUseBlocked .ownDefenceOrBusiness = false ∧ KeptUse.lawful .suppressingMessages = true ∧
    mayKeep .objectionToMarketing .neededToRecognise = some true := by decide

/-! ## Credit files joined with other data -/

/-- Whether the presumption that the credit file is lawful still holds. If the file is joined with data from elsewhere to make a profile or a score, it does not; that is no ban, the lawfulness must then be shown by the general rules (`none`).
[LO:2018:3 art. 20] «La presunción a la que se refiere el apartado 1 de este artículo no ampara los supuestos en que la información crediticia fuese asociada por la entidad que mantuviera el sistema a informaciones adicionales a las contempladas en dicho apartado, relacionadas con el deudor y obtenidas de otras fuentes, a fin de llevar a cabo un perfilado del mismo, en particular mediante la aplicación de técnicas de calificación crediticia.» -/
def presumedLawful (conditionsMet joinedWithOtherSourcesForProfile : Bool) : Option Bool :=
  if conditionsMet && !joinedWithOtherSourcesForProfile then some true else none

/-- To whom the debtor can turn: creditor and keeper of the file are controllers together. [LO:2018:3 art. 20] «tendrán la condición de corresponsables del tratamiento de los datos» -/
def jointControllers : List DataProtection.Answers := [.creditor, .system]

/-- Another keeper that joins the data itself (a bank with its own scoring) is not in this paragraph: it speaks of the entity that keeps the system. -/
theorem score_loses_the_presumption : presumedLawful true true = none ∧ presumedLawful true false = some true := by decide

end SpanishLaw.Public.DataAfterObjection
