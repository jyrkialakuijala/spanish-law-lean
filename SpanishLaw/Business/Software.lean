import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Computer programs

RDLEG 1/1996 arts. 95 to 104: protection of programs by copyright, who holds the rights, what the lawful user may do in spite of the contract, licences, infringement.

COVERS RDLEG:1996:1 95-100, 102, 104
LEFT OUT RDLEG:1996:1 97: collective and joint programs, see `Copyright.lean`
LEFT OUT RDLEG:1996:1 99: rights of one who transformed a program
LEFT OUT RDLEG:1996:1 96: programs that are part of a patent
LEFT OUT RDLEG:1996:1 101, 103: register and measures of protection
LEFT OUT RDLEG:1996:1 104: other acts that apply besides
-/

namespace SpanishLaw.Business.Software

open SpanishLaw.Core

/-- What of a program is protected. -/
inductive Element where
  | sourceCode | objectCode | preparatoryDocuments | manual
  /-- Ideas and principles, also those under the interfaces. -/
  | ideasAndPrinciples
  /-- A version made to harm a computer system. -/
  | malware
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 96] «El programa de ordenador será protegido únicamente si fuese original, en el sentido de ser una creación intelectual propia de su autor.» «La documentación técnica y los manuales de uso de un programa gozarán de la misma protección» «No estarán protegidos mediante los derechos de autor con arreglo a la presente Ley las ideas y principios en los que se basan cualquiera de los elementos de un programa de ordenador incluidos los que sirven de fundamento a sus interfaces.» «salvo aquellas creadas con el fin de ocasionar efectos nocivos a un sistema informático» -/
def Element.isProtected (e : Element) (original : Finding) : Option Bool :=
  match e with
  | .ideasAndPrinciples | .malware => some false
  | _ => original.decide true false

/-! ## Who holds the rights -/

inductive Maker where
  /-- Employee; `inFunctions`: in the tasks entrusted to him or on the employer's instructions. -/
  | employee (inFunctions agreedOtherwise : Bool)
  /-- Independent contractor (*freelance*); `transferred`: the contract transfers the rights. -/
  | contractor (transferred : Bool)
  deriving DecidableEq, Repr

/-- Whether the employer or client holds the exploitation rights. [RDLEG:1996:1 art. 97] «Cuando un trabajador asalariado cree un programa de ordenador, en el ejercicio de las funciones que le han sido confiadas o siguiendo las instrucciones de su empresario, la titularidad de los derechos de explotación correspondientes al programa de ordenador así creado, tanto el programa fuente como el programa objeto, corresponderán, exclusivamente, al empresario, salvo pacto en contrario.» For others the general rule holds: [RDLEG:1996:1 art. 97] «Será considerado autor del programa de ordenador la persona o grupo de
    personas naturales que lo hayan creado» [RDLEG:1996:1 art. 95] «en lo que no esté específicamente previsto en el mismo, por las disposiciones que resulten aplicables de la presente Ley» -/
def Maker.commissionerHolds : Maker → Bool
  | .employee inF agreed => inF && !agreed
  | .contractor t => t

/-- The client of a freelancer who agreed nothing on the rights does not own the program; the client of an employee does. -/
theorem silence_differs : (Maker.employee true false).commissionerHolds = true ∧ (Maker.contractor false).commissionerHolds = false := by decide

/-- Protection of a program whose author is a legal person: seventy years. For a natural person see `Copyright.worksUntil`. [RDLEG:1996:1 art. 98] «setenta años, computados desde el día 1 de enero del año siguiente al de la divulgación lícita del programa o al de su creación si no se hubiera divulgado» -/
def corporateProgramUntil (created : Date) (disclosed : Option Date) : Date := ⟨(disclosed.getD created).year + 70, 12, 31⟩

theorem corporate_program_example : corporateProgramUntil ⟨2020, 2, 1⟩ (some ⟨2024, 5, 1⟩) = ⟨2094, 12, 31⟩ := by decide

/-! ## Licences and the lawful user -/

/-- A licence that is silent is simple, cannot be passed on, and serves the user's own needs. [RDLEG:1996:1 art. 99] «cuando se produzca cesión del derecho de uso de un programa de ordenador, se entenderá, salvo prueba en contrario, que dicha cesión tiene carácter no exclusivo e intransferible, presumiéndose, asimismo, que lo es para satisfacer únicamente las necesidades del usuario» -/
structure Licence where
  provedExclusive : Bool
  provedTransferable : Bool
  provedForOthersNeeds : Bool
  deriving DecidableEq, Repr
def Licence.mayBePassedOn (l : Licence) : Bool := l.provedTransferable
def Licence.mayServeOthers (l : Licence) : Bool := l.provedForOthersNeeds

/-- But the sold copy itself can be sold on after its first sale in the Union, not hired out. [RDLEG:1996:1 art. 99] «La primera venta en la Unión Europea de una copia de un programa por el titular de los derechos o con su consentimiento, agotará el derecho de distribución de dicha copia, salvo el derecho de controlar el subsiguiente alquiler del programa o de una copia del mismo.» Whether a licence for a download is a sale the text does not say: an input. -/
def mayResellCopy (firstSoldInUnionWithConsent : Bool) : Bool := firstSoldInUnionWithConsent
def mayHireOutCopy (holderAllows : Bool) : Bool := holderAllows

/-- What a user does without leave of the holder. -/
inductive UserAct where
  /-- Copying or changing, also to correct errors, as needed for the intended use. -/
  | neededForUse
  /-- `needed`: necessary for the use to which he has a right. -/
  | backupCopy (needed : Bool)
  /-- Watching and testing it, to find its ideas, during the loading and running to which he has a right. -/
  | observe
  /-- Decompiling, within all the conditions of paragraphs 5 to 7. -/
  | decompileForInteroperability (allConditions : Bool)
  /-- Any other copy, also for personal use. -/
  | otherCopy
  deriving DecidableEq, Repr

/-- Whether it is allowed to the lawful user. `forbiddenByContract`: the contract excludes it.
    [RDLEG:1996:1 art. 100] «No necesitarán autorización del titular, salvo disposición contractual en contrario, la reproducción o transformación de un programa de ordenador incluida la corrección de errores, cuando dichos actos sean necesarios para la utilización del mismo por parte del usuario legítimo, con arreglo a su finalidad propuesta.» «La realización de una copia de seguridad por parte de quien tiene derecho a utilizar el programa no podrá impedirse por contrato en cuanto resulte necesaria para dicha utilización.» «estará facultado para observar, estudiar o verificar su funcionamiento, sin
    autorización previa del titular» «sea indispensable para obtener la información necesaria para la interoperabilidad de un programa creado de forma independiente con otros programas, siempre que se cumplan los siguientes requisitos» [RDLEG:1996:1 art. 99] «La reproducción total o parcial, incluso para uso personal, de un programa de ordenador, por cualquier medio y bajo cualquier forma, ya fuere permanente o transitoria.» «Sin perjuicio de lo dispuesto en el artículo 100 de esta Ley»
    `none`: the text does not say whether a contract can take the right away. -/
def UserAct.allowed (a : UserAct) (forbiddenByContract : Bool) : Option Bool :=
  match a with
  | .neededForUse => some !forbiddenByContract
  | .backupCopy needed => some needed
  | .observe => if forbiddenByContract then none else some true
  | .decompileForInteroperability ok => if !ok then some false else if forbiddenByContract then none else some true
  | .otherCopy => some false

/-- A clause against backup copies has no effect, one against the correction of errors has. -/
theorem backup_and_errors : (UserAct.backupCopy true).allowed true = some true ∧ UserAct.neededForUse.allowed true = some false := by decide

/-- FINDING: only the backup copy is expressly protected against the contract. For observing the program and for decompiling the act is silent, so it is open here whether a licence may forbid them. -/
theorem contract_against_study_open : UserAct.observe.allowed true = none ∧ (UserAct.decompileForInteroperability true).allowed true = none := by decide

/-- One who acquired exploitation rights may make later versions unless the contract forbids it. [RDLEG:1996:1 art. 100] «El autor, salvo pacto en contrario, no podrá oponerse a que el cesionario titular de derechos de explotación realice o autorice la realización de versiones sucesivas de su programa ni de programas derivados del mismo.» -/
def assigneeMayMakeVersions (holdsExploitationRights forbidden : Bool) : Bool := holdsExploitationRights && !forbidden

/-- Who infringes: one who without leave copies, changes or distributes the program and is not covered by the rights of the lawful user (`reservedAct`: an act of art. 99; `allowedToUser`: as answered by `UserAct.allowed`); one who circulates copies or holds them for trade, knowing or able to presume that they are unlawful; one who trades in tools with the sole use of removing protection. [RDLEG:1996:1 art. 102] «sin perjuicio de lo establecido en el artículo 100» «quienes, sin autorización del titular de los mismos, realicen los actos previstos en el artículo 99» «conociendo o pudiendo presumir su naturaleza ilegítima» «cualquier instrumento cuyo único uso sea facilitar la supresión o neutralización no autorizadas de cualquier dispositivo técnico utilizado para proteger un programa de ordenador» -/
def infringes (reservedAct leave : Bool) (allowedToUser : Option Bool) (circulatesOrHoldsForTrade couldPresumeUnlawful toolOnlyForRemoval : Bool) : Option Bool :=
  if (circulatesOrHoldsForTrade && couldPresumeUnlawful) || toolOnlyForRemoval then some true
  else if !reservedAct || leave then some false else allowedToUser.map (!·)

/-- A lawful user who makes the backup copy he needs does not infringe, though he has no leave. -/
theorem lawful_user_does_not_infringe : infringes true false ((UserAct.backupCopy true).allowed true) false false false = some false ∧ infringes true false (UserAct.otherCopy.allowed false) false false false = some true := by decide

end SpanishLaw.Business.Software
