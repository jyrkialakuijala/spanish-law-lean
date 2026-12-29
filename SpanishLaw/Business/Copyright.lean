import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Copyright

Texto refundido de la Ley de Propiedad Intelectual (RDLEG 1/1996): protected works, authors, moral and economic rights, how long they last, some limits, the share in resales of art, damages. Contracts are in `CopyrightContracts.lean`, programs in `Software.lean`.

COVERS RDLEG:1996:1 1, 5-8, 10, 13-15, 17-21, 24, 26-31, 32, 34, 39, 112, 119, 125, 127-130, 133-136, 138, 140
COVERS RDLEG:1996:1 dt-4, dt-21, dt-22
LEFT OUT RDLEG:1996:1 7, 9: use of a single contribution, works that include others
LEFT OUT RDLEG:1996:1 2, 3: copyright beside ownership of the thing and industrial property
LEFT OUT RDLEG:1996:1 31-bis, 31-ter: use for security and proceedings, and for persons with disabilities
LEFT OUT RDLEG:1996:1 dt-2: works that legal persons acquired originally under the act of 1879, eighty years from publication
LEFT OUT RDLEG:1996:1 11, 12: derived works and collections, beside the rights in what they contain
LEFT OUT RDLEG:1996:1 15: works not disclosed in the lifetime of the author
LEFT OUT RDLEG:1996:1 19: hire and loan
LEFT OUT RDLEG:1996:1 20: satellite and cable
LEFT OUT RDLEG:1996:1 21: rights of the author of the older work
LEFT OUT RDLEG:1996:1 24: how the collecting societies are told and pay; foreign authors
LEFT OUT RDLEG:1996:1 25: compensation for private copying
LEFT OUT RDLEG:1996:1 28: single identified contributions to collective works; songs with words
LEFT OUT RDLEG:1996:1 31: passing technical copies
LEFT OUT RDLEG:1996:1 32: press reviews, search engines, copies in schools and universities
LEFT OUT RDLEG:1996:1 129-bis: agreements with online services
LEFT OUT RDLEG:1996:1 133: rights that exist in the contents of the database
LEFT OUT RDLEG:1996:1 34: free uses of an original database
LEFT OUT RDLEG:1996:1 dt-19: phonograms still protected on 22 December 2002
LEFT OUT RDLEG:1996:1 dt-21: songs with words, orphan works
LEFT OUT RDLEG:1996:1 138: orders against intermediaries, urgent measures
-/

namespace SpanishLaw.Business.Copyright

open SpanishLaw.Core

/-! ## Works and authors -/

/-- Copyright exists by creation alone. `original`: a creation of its own. `publicAct`: law, decree, their drafts, court decision, act or opinion of a public body, or an official translation of one.
    [RDLEG:1996:1 art. 1] «corresponde al autor por el solo hecho de su creación» [RDLEG:1996:1 art. 10] «todas las creaciones originales literarias, artísticas o científicas expresadas por cualquier medio o soporte, tangible o intangible» [RDLEG:1996:1 art. 13] «No son objeto de propiedad intelectual las disposiciones legales o reglamentarias y sus correspondientes proyectos» -/
def isProtected (original : Finding) (publicAct _registered : Bool) : Option Bool := if publicAct then some false else original.decide true false

theorem registration_not_needed (o : Finding) (p : Bool) : isProtected o p true = isProtected o p false := rfl

/-- How the work came about. -/
inductive Origin where
  | single
  /-- One result of the joint work of several. -/
  | joint
  /-- On the initiative and under the coordination of one who publishes it under his name, contributions merged. `agreedOtherwise`: the contract gives the rights to others. -/
  | collective (agreedOtherwise : Bool)
  deriving DecidableEq, Repr

inductive Holder where
  | author | allCoauthorsTogether | publisherOfCollectiveWork | asAgreed
  deriving DecidableEq, Repr

/-- Whom the rights belong to at first. [RDLEG:1996:1 art. 5] «Se considera autor a la persona natural que crea alguna obra literaria, artística o científica.» «No obstante, de la protección que esta Ley concede al autor se podrán beneficiar personas jurídicas en los casos expresamente previstos en ella.» [RDLEG:1996:1 art. 7] «Los derechos sobre una obra que sea resultado unitario de la colaboración de varios autores corresponden a todos ellos.» [RDLEG:1996:1 art. 8] «Salvo pacto en contrario, los derechos sobre la obra colectiva corresponderán a la persona que la edite y divulgue bajo su nombre.» -/
def Origin.holder : Origin → Holder
  | .single => .author
  | .joint => .allCoauthorsTogether
  | .collective false => .publisherOfCollectiveWork
  | .collective true => .asAgreed

/-- Who is named on the work is presumed the author. [RDLEG:1996:1 art. 6] «Se presumirá autor, salvo prueba en contrario, a quien aparezca como tal en la obra, mediante su nombre, firma o signo que lo identifique.» -/
def presumedAuthor (namedOnWork contraryProved : Bool) : Bool := namedOnWork && !contraryProved

/-- Publishing or changing a joint work needs all; once published no one may refuse without a reason that it be exploited in the same form. [RDLEG:1996:1 art. 7] «Para divulgar y modificar la obra se requiere el consentimiento de todos los coautores. En defecto de acuerdo, el Juez resolverá.» «ningún coautor puede rehusar injustificadamente su consentimiento para su explotación en la forma en que se divulgó» -/
def coauthorMayRefuse (alreadyPublished sameForm goodReason : Bool) : Bool := !(alreadyPublished && sameForm) || goodReason

/-- Moral rights cannot be given up or sold. -/
inductive MoralRight where
  | disclosure | name | authorship | integrity | change | withdrawal | accessToUniqueCopy
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 14] «Corresponden al autor los siguientes derechos irrenunciables e inalienables» A clause that gives them up has no effect. -/
def waiverValid (_ : MoralRight) : Bool := false

/-- After death authorship and integrity are defended without limit of time by the person named in the will or else the heirs; disclosure for seventy years. [RDLEG:1996:1 art. 15] «sin límite de tiempo, a la persona natural o jurídica a la que el autor se lo haya confiado expresamente por disposición de última voluntad. En su defecto, el ejercicio de estos derechos corresponderá a los herederos» «durante un plazo de setenta años desde su muerte o declaración de fallecimiento» -/
def MoralRight.exercisedAfterDeath (r : MoralRight) (yearsSinceDeath : Nat) : Bool :=
  match r with
  | .authorship | .integrity => true
  | .disclosure => decide (yearsSinceDeath < 70)
  | _ => false

/-! ## Exploitation -/

inductive ExploitationAct where
  | reproduction
  /-- Copies on a material carrier; `alreadySoldInUnion`: this copy was first sold in the Union by the holder or with his consent. -/
  | distributionBySale (alreadySoldInUnion : Bool)
  /-- Making available online, performance, broadcast; `strictlyDomestic`: within the home and not connected to a network. -/
  | publicCommunication (strictlyDomestic : Bool)
  /-- `parody` of a published work that cannot be confused with it and does no harm to it or its author. -/
  | transformation (parody : Bool)
  deriving DecidableEq, Repr

/-- Whether the act needs the holder's leave, apart from the limits below.
    [RDLEG:1996:1 art. 17] «que no podrán ser realizadas sin su autorización, salvo en los casos previstos en la presente Ley» [RDLEG:1996:1 art. 18] «la fijación directa o indirecta, provisional o permanente, por cualquier medio y en cualquier forma, de toda la obra o de parte de ella» [RDLEG:1996:1 art. 19] «este derecho se agotará con la primera, si bien sólo para las ventas y transmisiones de propiedad sucesivas que se realicen en dicho ámbito territorial» [RDLEG:1996:1 art. 20] «No se considerará pública la comunicación cuando se celebre dentro de un ámbito estrictamente doméstico que no
    esté integrado o conectado a una red de difusión de cualquier tipo.» [RDLEG:1996:1 art. 39] «la parodia de la obra divulgada, mientras no implique riesgo de confusión con la misma ni se infiera un daño a la obra original o a su autor» [RDLEG:1996:1 art. 21] «su traducción, adaptación y cualquier otra modificación en su forma de la que se derive una obra diferente» -/
def ExploitationAct.needsLeave : ExploitationAct → Bool
  | .reproduction => true
  | .distributionBySale sold => !sold
  | .publicCommunication domestic => !domestic
  | .transformation parody => !parody

/-- Private copy. [RDLEG:1996:1 art. 31] «Sin perjuicio de la compensación equitativa prevista en el artículo 25, no necesita autorización del autor la reproducción, en cualquier soporte, sin asistencia de terceros, de obras ya divulgadas, cuando concurran simultáneamente las siguientes circunstancias» «por una persona física exclusivamente para su uso privado, no profesional ni empresarial» «a partir de una fuente lícita» «no sea objeto de una utilización colectiva ni lucrativa, ni de distribución mediante precio» Not for «Las bases de datos electrónicas.» «Los programas de ordenador, en aplicación de la letra a)
    del artículo 99.» nor for works taken from an online service that authorizes copies by contract. -/
structure PrivateCopy where
  published : Bool
  withoutThirdParties : Bool
  naturalPersonForPrivateUse : Bool
  /-- From a lawful source, without breaking the conditions of access to the work. -/
  lawfulSource : Bool
  collectiveOrGainfulUse : Bool
  programOrElectronicDatabase : Bool
  onlineServiceUnderContract : Bool
  deriving DecidableEq, Repr

def PrivateCopy.free (c : PrivateCopy) : Bool :=
  c.published && c.withoutThirdParties && c.naturalPersonForPrivateUse && c.lawfulSource && !c.collectiveOrGainfulUse && !c.programOrElectronicDatabase && !c.onlineServiceUnderContract

theorem copy_from_unlawful_source (a b c d e f : Bool) : PrivateCopy.free ⟨a, b, c, false, d, e, f⟩ = false := by simp [PrivateCopy.free]

/-- Quotation. [RDLEG:1996:1 art. 32] «siempre que se trate de obras ya divulgadas y su inclusión se realice a título de cita o para su análisis, comentario o juicio crítico. Tal utilización solo podrá realizarse con fines docentes o de investigación, en la medida justificada por el fin de esa incorporación e indicando la fuente y el nombre del autor de la obra utilizada» -/
def quotationFree (published forComment teachingOrResearch withinPurpose sourceNamed : Bool) : Bool := published && forComment && teachingOrResearch && withinPurpose && sourceNamed

/-- A quotation in advertising is not covered, however short and well attributed. -/
theorem quotation_in_advertising : quotationFree true true false true true = false := rfl

/-! ## Duration -/

/-- Last day of a protection of `years` years from 1 January after the event. [RDLEG:1996:1 art. 30] «se computarán desde el día 1 de enero del año siguiente al de la muerte o declaración de fallecimiento del autor o al de la divulgación lícita de la obra, según proceda» -/
def lastDay (event : Date) (years : Nat) : Date := ⟨event.year + years, 12, 31⟩

/-- Last day for a work whose author, or last surviving co-author, died on `death`; `none` for authors dead before 7 December 1987, whose works follow the act of 1879, not among the sources.
    [RDLEG:1996:1 art. 26] «durarán toda la vida del autor y setenta años después de su muerte o declaración de fallecimiento» [RDLEG:1996:1 art. 28] «setenta años desde la muerte o declaración de fallecimiento del último coautor superviviente» [RDLEG:1996:1 art. dt-4] «Los derechos de explotación de las obras creadas por autores fallecidos antes del 7 de diciembre de 1987 tendrán la duración prevista en la Ley de 10 de enero de 1879 sobre Propiedad Intelectual.» -/
def worksUntil (death : Date) : Option Date := if death < ⟨1987, 12, 7⟩ then none else some (lastDay death 70)

/-- Works not counted from a death: anonymous or under a pseudonym that hides the author, collective works whose authors are not named. [RDLEG:1996:1 art. 27] «durarán setenta años desde su divulgación lícita» «Cuando antes de cumplirse este plazo fuera conocido el autor» «será de aplicación lo dispuesto en el artículo precedente» [RDLEG:1996:1 art. 28] «durarán setenta años desde la divulgación lícita de la obra protegida. No obstante, si las personas naturales que hayan creado la obra son identificadas como autores en las versiones de la misma que se hagan accesibles al público, se estará a lo dispuesto en los artículos 26 ó 28.1, según proceda.» Parts
    that appear apart count apart: [RDLEG:1996:1 art. 29] «dicho plazo se computará por separado para cada elemento» -/
def unnamedUntil (firstLawfulDisclosure : Date) : Date := lastDay firstLawfulDisclosure 70

/-- Works of which the author is not known and that nobody has lawfully disclosed. [RDLEG:1996:1 art. 27] «Los derechos de explotación de las obras que no hayan sido divulgadas lícitamente durarán setenta años desde la creación de éstas, cuando el plazo de protección no sea computado a partir de la muerte o declaración de fallecimiento del autor o autores.» -/
def undisclosedUntil (created : Date) : Date := lastDay created 70

theorem duration_examples : worksUntil ⟨1990, 3, 1⟩ = some ⟨2060, 12, 31⟩ ∧ worksUntil ⟨1987, 12, 6⟩ = none ∧ unnamedUntil ⟨2000, 6, 1⟩ = ⟨2070, 12, 31⟩ := by decide

/-- Neighbouring rights, by the event that counts. -/
inductive Neighbour where
  /-- Performer; `published`: first lawful publication or communication of a recording. -/
  | performer (performed : Date) (published : Option Date) (inPhonogram : Bool)
  /-- First lawful publication, and first lawful communication to the public, which counts only if there was no publication in time. -/
  | phonogramProducer (recorded : Date) (published communicated : Option Date)
  | audiovisualProducer (made : Date) (disclosed : Option Date)
  | broadcaster (firstBroadcast : Date)
  /-- Photograph that is not original. -/
  | merePhotograph (taken : Date)
  /-- One who first discloses an unpublished work of the public domain. -/
  | firstDiscloser (disclosed : Date)
  /-- Publisher of an edition of an unprotected work, recognizable by its typography and layout. -/
  | editionOfUnprotectedWork (published : Date)
  /-- Press publication, for online services; not if first published before 6 June 2019. -/
  | press (published : Date)
  /-- Database made with substantial investment: end of making; first made available, if within the period. -/
  | database (finished : Date) (available : Option Date)
  deriving DecidableEq, Repr

/-- An event counts only if it falls within the first period. -/
private def within (start : Date) (years : Nat) (event : Option Date) : Option Date := event.filter (fun d => decide (d ≤ lastDay start years))

/-- Protection of sound recordings under the wording in force until the reform: fifty years from the event. The seventy years are only for recordings still protected on 1 November 2013; for older ones the answer is `none`, since it depends on the law of their time. -/
private def soundRecording (event : Date) (years : Nat) : Option Date := if lastDay event 50 < ⟨2013, 11, 1⟩ then none else some (lastDay event years)

/-- Last day. [RDLEG:1996:1 art. 112] «cincuenta años, computados desde el día 1 de enero del año siguiente al de la interpretación o ejecución» «No obstante, si, dentro de dicho período, se publica o se comunica lícitamente al público, por un medio distinto al fonograma, una grabación de la interpretación o ejecución» «Si la publicación o comunicación pública de la grabación de la interpretación o ejecución se produjera en un fonograma, los mencionados derechos expirarán a los setenta años» [RDLEG:1996:1 art. 119] «No obstante, si el fonograma se publica lícitamente durante dicho período, los derechos expirarán setenta años después de la fecha de la primera publicación lícita. Si durante el citado período no se efectúa publicación lícita alguna pero el fonograma se comunica lícitamente al público, los derechos expirarán setenta años después de la fecha de la primera comunicación lícita al público.» [RDLEG:1996:1 art. dt-21] «gocen de protección, a fecha 1 de noviembre de 2013, conforme a la legislación aplicable antes de esa fecha» [RDLEG:1996:1 art. 129] «Toda persona que divulgue lícitamente una obra inédita que esté en dominio público» [RDLEG:1996:1 art. 130] «durarán veinticinco años, computados desde el día 1 de enero del año siguiente al de la divulgación lícita de la obra» [RDLEG:1996:1 art. 125] «No obstante, si, dentro de dicho período, la grabación se divulga lícitamente, los
    citados derechos expirarán a los cincuenta años desde la divulgación» [RDLEG:1996:1 art. 127] «durarán cincuenta años» [RDLEG:1996:1 art. 128] «Este derecho tendrá una duración de veinticinco años computados desde el día 1 de enero del año siguiente a la fecha de realización de la fotografía o reproducción.» [RDLEG:1996:1 art. 130] «Los derechos reconocidos en el artículo 129 bis durarán dos años contados desde el 1 de enero del año siguiente al de la fecha de la publicación de prensa.» [RDLEG:1996:1 art. 136] «expirará
    quince años después del 1 de enero del año siguiente a la fecha en que haya terminado dicho proceso» «el plazo de protección expirará a los quince años, contados desde el 1 de enero siguiente a la fecha en que la base de datos hubiese sido puesta a disposición del público por primera vez» [RDLEG:1996:1 art. dt-22] «no se aplicarán a las publicaciones de prensa que se hayan publicado por vez primera antes del 6 de junio de 2019» -/
def Neighbour.until_ : Neighbour → Option Date
  | .performer p published phonogram =>
    match within p 50 published with
    | none => soundRecording p 50
    | some d => soundRecording d (if phonogram then 70 else 50)
  | .phonogramProducer r p c =>
    match within r 50 p, within r 50 c with
    | some d, _ => soundRecording d 70
    | none, some d => soundRecording d 70
    | none, none => soundRecording r 50
  | .audiovisualProducer m d => some (lastDay ((within m 50 d).getD m) 50)
  | .broadcaster b => some (lastDay b 50)
  | .merePhotograph t => some (lastDay t 25)
  | .firstDiscloser d => some (lastDay d 25)
  | .editionOfUnprotectedWork p => some (lastDay p 25)
  | .press p => if p < ⟨2019, 6, 6⟩ then none else some (lastDay p 2)
  | .database f a => some (lastDay ((within f 15 a).getD f) 15)

/-- A record of 1965 is protected until the end of 2035, one of 1962 was free before the reform and stays so under the present text (`none`); a record made in 1990 and only broadcast, in 2001, until 2071. -/
theorem records :
    Neighbour.until_ (.phonogramProducer ⟨1965, 2, 1⟩ (some ⟨1965, 9, 1⟩) none) = some ⟨2035, 12, 31⟩ ∧ Neighbour.until_ (.phonogramProducer ⟨1962, 2, 1⟩ (some ⟨1962, 9, 1⟩) none) = none ∧
    Neighbour.until_ (.phonogramProducer ⟨1990, 2, 1⟩ none (some ⟨2001, 9, 1⟩)) = some ⟨2071, 12, 31⟩ ∧ Neighbour.until_ (.performer ⟨1990, 2, 1⟩ (some ⟨1995, 1, 1⟩) false) = some ⟨2045, 12, 31⟩ := by decide

/-- A snapshot of 2001 is free from 1 January 2027; the same picture as an original work would last seventy years after the photographer's death. -/
theorem snapshot : Neighbour.until_ (.merePhotograph ⟨2001, 8, 5⟩) = some ⟨2026, 12, 31⟩ ∧ worksUntil ⟨2020, 8, 5⟩ = some ⟨2090, 12, 31⟩ := by decide

/-- A database is protected for its investment alone. [RDLEG:1996:1 art. 133] «puede prohibir la extracción y/o reutilización de la totalidad o de una parte sustancial del contenido de ésta, evaluada cualitativa o cuantitativamente, siempre que la obtención, la verificación o la presentación de dicho contenido representen una inversión sustancial» -/
def databaseExtractionForbidden (substantialInvestment substantialPart : Finding) : Option Bool :=
  if substantialInvestment = .denied ∨ substantialPart = .denied then some false
  else if substantialInvestment = .established ∧ substantialPart = .established then some true else none

/-- Small parts are free once, not again and again. [RDLEG:1996:1 art. 133] «no estarán autorizadas la extracción y/o reutilización repetidas o sistemáticas de partes no sustanciales del contenido de una base de datos que supongan actos contrarios a una explotación normal de dicha base o que causen un perjuicio injustificado a los intereses legítimos del fabricante» -/
def smallPartsForbidden (repeatedOrSystematic : Bool) (againstNormalUseOrHarmful : Finding) : Option Bool := if repeatedOrSystematic then againstNormalUseOrHarmful.decide true false else some false

/-- Clauses against the lawful user of a database that are void: those that forbid him the access and normal use, or the extraction of parts that are not substantial. If he is authorized for a part only, this holds for that part. [RDLEG:1996:1 art. 34] «todos los actos que sean necesarios para el acceso al contenido de la base de datos y a su normal utilización por el propio usuario» «Cualquier pacto en contrario a lo establecido en esta disposición será nulo de pleno derecho.» [RDLEG:1996:1 art. 134] «no podrá impedir al usuario legítimo de dicha base extraer y/o reutilizar partes no sustanciales de su contenido» -/
def databaseClauseVoid (forbidsNormalUse forbidsSmallParts withinAuthorizedPart : Bool) : Bool := (forbidsNormalUse || forbidsSmallParts) && withinAuthorizedPart

/-- When the lawful user may take even a substantial part. [RDLEG:1996:1 art. 135] «Cuando se trate de una extracción para fines privados del contenido de una base de datos no electrónica.» «con fines ilustrativos de enseñanza o de investigación científica en la medida justificada por el objetivo no comercial que se persiga y siempre que se indique la fuente» «para fines de seguridad pública o a efectos de un procedimiento administrativo o judicial» «que cause un perjuicio injustificado a los intereses legítimos del titular del derecho» -/
def substantialPartFree (privateFromPaper nonCommercialTeachingOrResearchWithSource securityOrProceedings unjustifiedHarm : Bool) : Bool :=
  (privateFromPaper || nonCommercialTeachingOrResearchWithSource || securityOrProceedings) && !unjustifiedHarm

/-! ## The author's share in resales of works of art -/

/-- Part of a price between two bounds. -/
private def slice (price low high : Nat) : Nat := min price high - low

/-- The scale. Prices in euro cents, without tax; the result is rounded down to the cent, on which the text is silent. [RDLEG:1996:1 art. 24] «El 4 % de los primeros 50.000 euros del precio de la reventa.» «El 3 % de la parte del precio de la reventa comprendida entre 50.000,01 y 200.000 euros.» «El 1 % de la parte del precio de la reventa comprendida entre 200.000,01 y 350.000 euros.» «El 0,5 % de la parte del precio de la reventa comprendida entre 350.000,01 y 500.000 euros.» «El 0,25 % de la parte del precio de la reventa que exceda de 500.000 euros.» «En ningún caso el importe total del derecho podrá exceder de
    12.500 euros.» -/
def resaleScale (price : NatCents) : NatCents :=
  min (euros 12500) ((400 * slice price 0 (euros 50000) + 300 * slice price (euros 50000) (euros 200000) + 100 * slice price (euros 200000) (euros 350000) + 50 * slice price (euros 350000) (euros 500000) + 25 * (price - euros 500000)) / 10000)

structure Resale where
  price : NatCents
  /-- A dealer, gallery, auction house or other professional takes part as seller, buyer or go-between. -/
  professionalTakesPart : Bool
  /-- A gallery resells what it bought directly from the author not more than three years before. -/
  galleryBoughtFromAuthorWithinThreeYears : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 24] «El derecho de participación de los autores nacerá cuando el precio de la reventa sea igual o superior a 800 euros, excluidos los impuestos» «siempre que el período transcurrido entre esta primera adquisición y la reventa no supere tres años y el precio de reventa no exceda de 10.000 euros excluidos impuestos» «inalienable, irrenunciable» -/
def Resale.share (r : Resale) : NatCents :=
  if !r.professionalTakesPart || decide (r.price < euros 800) || (r.galleryBoughtFromAuthorWithinThreeYears && decide (r.price ≤ euros 10000)) then 0 else resaleScale r.price

theorem resale_examples :
    Resale.share ⟨euros 60000, true, false⟩ = euros 2300 ∧ Resale.share ⟨euros 60000, false, false⟩ = 0 ∧ Resale.share ⟨euros 10000, true, true⟩ = 0 ∧ Resale.share ⟨euros 799, true, false⟩ = 0 ∧ Resale.share ⟨euros 1000000, true, false⟩ = euros 10000 := by decide

/-- The cap of 12,500 euros is reached exactly at a price of 2,000,000 euros. -/
theorem cap_reached : resaleScale (euros 1999000) < euros 12500 ∧ resaleScale (euros 2000000) = euros 12500 ∧ resaleScale (euros 9000000) = euros 12500 := by decide

/-! ## Damages -/

/-- The injured party chooses. `loss`: the negative economic consequences, lost profit and the infringer's gains, as assessed; `licenceFee`: what leave would have cost; `moral`: moral damage, due without economic loss.
    [RDLEG:1996:1 art. 140] «a elección del perjudicado, conforme a alguno de los criterios siguientes» «En el caso de daño moral procederá su indemnización, aun no probada la existencia de perjuicio económico.» «La cantidad que como remuneración hubiera percibido el perjudicado, si el infractor hubiera pedido autorización» [RDLEG:1996:1 art. 138] «la indemnización de los daños materiales y morales causados»
    Reading adopted: moral damage is added to either criterion, though art. 140 names it under the first; art. 138 grants both kinds without distinction. -/
def damages (chooseFee : Bool) (loss licenceFee moral costOfInquiry : NatCents) : NatCents := (if chooseFee then licenceFee else loss) + moral + costOfInquiry

theorem moral_damage_alone (m : NatCents) : damages false 0 0 m 0 = m := by simp [damages]

/-- Last day to claim damages, from the day on which the action could be brought. [RDLEG:1996:1 art. 140] «prescribirá a los cinco años desde que el legitimado pudo ejercitarla» -/
def claimUntil (couldAct : Date) : Date := civilExpiry couldAct (.years 5)

/-- Others who answer. [RDLEG:1996:1 art. 138] «quien induzca a sabiendas la conducta infractora; quien coopere con la misma, conociendo la conducta infractora o contando con indicios razonables para conocerla; y quien, teniendo un interés económico directo en los resultados de la conducta infractora, cuente con una capacidad de control sobre la conducta del infractor» -/
def answersForAnother (inducesKnowingly cooperatesWithReasonToKnow directInterest control : Bool) : Bool := inducesKnowingly || cooperatesWithReasonToKnow || (directInterest && control)

end SpanishLaw.Business.Copyright
