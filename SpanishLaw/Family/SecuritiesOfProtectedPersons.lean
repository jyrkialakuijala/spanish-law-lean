import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Family.ActsForOthers

/-!
# Securities of minors and of persons with support: when a court must agree

A sale, purchase, pledge or subscription right on the securities account of a minor or of an adult with support measures: which representative acts alone, who needs the
court, when reinvestment is enough, what the money may be used for, and what the bank may ask. It joins the lists of `Family/ActsForOthers` and `Family/CapacitySupport`.

COVERS CC 164-166, 224, 247, 255, 259, 264, 269, 287, 288, 290
COVERS L:2015:15 61-66
COVERS L:2003:41 5
COVERS RD:2012:1082 4
LEFT OUT CC 165, 247, 255, 264, 269: matters that do not touch securities
LEFT OUT CC 287: the acts of the list that are not on movable property
LEFT OUT L:2003:41 5: replacement and exclusion of administrators, leave to do without the court on request of the prosecutor
LEFT OUT RD:2012:1082 4: other rules on units of funds (`Business/StaffDealingAndFundReports`)
LEFT OUT L:2015:15 61, 62, 64, 65: competence, hearing by the prosecutor, appeal
LEFT OUT LO:1996:1 9: how the child is heard, and when his view may be learnt through others instead
Scope: persons to whom the Civil Code applies; a regional civil law can have its own list. Whether one parent can act for both is the rule on parental authority, not repeated here.
-/

namespace SpanishLaw.Family.SecuritiesOfProtectedPersons

open SpanishLaw.Core
open SpanishLaw.Family.ActsForOthers (Goods PropertyAct Route parentsNeed guardianNeeds)

/-! ## Who acts, and for what -/

/-- Who gives the order for the owner of the securities. -/
inductive Actor where
  /-- Parents with parental authority. `sixteenInDeed`: the child has turned sixteen and agrees in a public document. -/
  | parents (sixteenInDeed : Bool)
  | guardianOfMinor
  /-- The minor who is emancipated, alone. -/
  | emancipatedMinor
  /-- Curator with powers of representation for this act. `judgmentNamesTheAct`: the judgment itself asks for leave for this act, beyond the list of the code. -/
  | representingCurator (judgmentNamesTheAct : Bool)
  /-- Curator who only assists: the person gives the order himself, with him. -/
  | assistingCurator
  /-- Guardian in fact (*guardador de hecho*) who acts for the person: see `guardianInFactNeedsCourt`. -/
  | guardianInFact (small personalMeaning : Bool)
  /-- Holder of a lasting power for all business. `powerSettlesIt`: the power itself says who may do this act and that no court is needed. -/
  | attorney (powerSettlesIt : Bool)
  /-- The adult himself, whose measures do not reach this act. -/
  | personHimself
  deriving DecidableEq, Repr

inductive Paper where
  /-- Admitted to an official market. -/
  | listed
  /-- Listed too, but of extraordinary value or of special personal or family meaning, such as the family's block in its own firm. -/
  | listedOfSpecialWeight
  | unlisted
  /-- Units of an investment fund. -/
  | fundUnit
  deriving DecidableEq, Repr

inductive Order where
  /-- Sale or redemption. `reinvested`: the money goes into goods or securities that are safe. -/
  | sell (what : Paper) (reinvested : Finding)
  /-- Pledge or other charge. -/
  | pledge (what : Paper)
  | sellSubscriptionRight
  /-- To buy with money of the person. -/
  | buy (what : Paper)
  /-- To buy on credit. -/
  | buyWithLoan (what : Paper)
  deriving DecidableEq, Repr

/-- Why the guardian in fact and the attorney stand where they stand.
[CC art. 264] «Cuando, excepcionalmente, se requiera la actuación representativa del guardador de hecho, este habrá de obtener la autorización para realizarla» «actos jurídicos sobre bienes de esta que tengan escasa relevancia económica y carezcan de especial significado personal o familiar.» `small`: of little weight, which he may do alone if it has no personal or family meaning. READING: also for an act of the list of article 287, for the exception stands after both rules.
[CC art. 259] «y, en ambos casos, comprenda todos los negocios del otorgante, el apoderado, sobrevenida la situación de necesidad de apoyo, quedará sujeto a las reglas aplicables a la curatela en todo aquello no previsto en el poder, salvo que el poderdante haya determinado otra cosa.»
[CC art. 255] «Podrá también establecer el régimen de actuación, el alcance de las facultades de la persona o personas que le hayan de prestar apoyo» -/
def guardianInFactNeedsCourt (small personalMeaning : Bool) : Bool := !small || personalMeaning

/-- What the act on securities needs: `some true`, the court beforehand; `none`: open.
Parents: every sale of securities, listed or not, save the subscription right, unless the child of sixteen agrees in a deed or the price is reinvested in something safe. What is safe the code does not say, so it is a finding. The word is a sale or other transfer, so a pledge has no help from reinvestment.
Guardian and representing curator: unlisted securities, and for the curator whatever the judgment names besides. Whether listed ones of extraordinary value or special family meaning fall under the other heads of the same number, or are let out because only unlisted securities are named: open. The sale of units of a fund is a redemption by the fund, not a sale on a market, and article 287 speaks of securities not listed on official markets: open.
Purchases are in no list; on credit the loan is what needs the court.
[CC art. 166] «Los padres no podrán» «enajenar o gravar sus bienes inmuebles, establecimientos mercantiles o industriales, objetos preciosos y valores mobiliarios, salvo el derecho de suscripción preferente de acciones, sino por causas justificadas de utilidad o necesidad y previa la autorización del Juez del domicilio, con audiencia del Ministerio Fiscal.» «No será necesaria autorización judicial si el menor hubiese cumplido dieciséis años y consintiere en documento público, ni para la enajenación de valores mobiliarios siempre que su importe se reinvierta en bienes o valores seguros.»
[CC art. 224] «Serán aplicables a la tutela, con carácter supletorio, las normas de la curatela.»
[CC art. 287] «necesita autorización judicial para los actos que determine la resolución y, en todo caso, para los siguientes» «Enajenar o gravar bienes inmuebles, establecimientos mercantiles o industriales, bienes o derechos de especial significado personal o familiar, bienes muebles de extraordinario valor, objetos preciosos y valores mobiliarios no cotizados en mercados oficiales de la persona con medidas de apoyo» «Se exceptúa la venta del derecho de suscripción preferente de acciones.» «Dar y tomar dinero a préstamo y prestar aval o fianza.» -/
def needsCourt (a : Actor) (o : Order) : Option Bool :=
  match a with
  | .parents sixteen =>
    if sixteen then some false
    else match o with
      | .sell _ reinvested => reinvested.decide false true
      | .pledge _ => some true
      | .sellSubscriptionRight | .buy _ | .buyWithLoan _ => some false
  | .guardianOfMinor => byList o
  | .representingCurator named => if named then some true else byList o
  | .attorney settled => if settled then some false else byList o
  | .guardianInFact small meaning => some (guardianInFactNeedsCourt small meaning)
  | .emancipatedMinor | .assistingCurator | .personHimself => some false
where
  /-- The list for curators. -/
  byList : Order → Option Bool
    | .sell .listed _ | .pledge .listed | .sellSubscriptionRight => some false
    | .sell .unlisted _ | .pledge .unlisted | .buyWithLoan _ => some true
    | .sell .fundUnit _ | .pledge .fundUnit | .sell .listedOfSpecialWeight _ | .pledge .listedOfSpecialWeight => none
    | .buy _ => some false

/-- The emancipated minor. [CC art. 247] «no podrá el emancipado tomar dinero a préstamo, gravar o enajenar bienes inmuebles y establecimientos mercantiles o industriales u objetos de extraordinario valor sin consentimiento de sus progenitores» Securities are not among them unless they count as objects of extraordinary value, which is left open: `none`. What he borrows to buy needs the parents. -/
def emancipatedNeedsParents (o : Order) (extraordinaryValue : Bool) : Option Bool :=
  match o with
  | .buyWithLoan _ => some true
  | .buy _ => some false
  | _ => if extraordinaryValue then none else some false

/-- Who must sign with the person when the curator only assists. The court judgment names the acts. [CC art. 269] «La autoridad judicial determinará los actos para los que la persona requiere asistencia del curador en el ejercicio de su capacidad jurídica» [CC art. 287] «El curador que ejerza funciones de representación de la persona que precisa el apoyo necesita autorización judicial para los actos que determine la resolución y, en todo caso, para los siguientes» So the list is not for him. -/
def curatorSignsToo (judgmentNamesTheAct : Bool) : Bool := judgmentNamesTheAct

/-! ## Who administers at all -/

/-- Where the securities come from. -/
inductive Source where
  | ordinary
  /-- Given or left on the express order that the parents do not administer. -/
  | givenWithOtherAdministrator
  /-- Inherited where a parent was disinherited or unworthy. -/
  | parentShutOut
  /-- Earned by the work of the child over sixteen. -/
  | earnedByChildOfSixteen
  deriving DecidableEq, Repr

inductive Administrator where
  | parents
  | namedByGiver
  /-- Whom the deceased named, else the other parent, else one named by the court. -/
  | namedElseOtherParentElseCourt
  /-- The child for ordinary acts, with the parents for the others. -/
  | childWithParentsForMore
  deriving DecidableEq, Repr

/-- [CC art. 164] «Se exceptúan de la administración paterna» «Los bienes adquiridos por título gratuito cuando el disponente lo hubiere ordenado de manera expresa.» «serán administrados por la persona designada por el causante y, en su defecto y sucesivamente, por el otro progenitor o por un administrador judicial especialmente nombrado.» «Los actos de administración ordinaria serán realizados por el hijo, que necesitará el consentimiento de los padres para los que excedan de ella.»
Who administers under a gift also asks for the leave: [L:2015:15 art. 62] «deberá solicitar la autorización, si fuere precisa, el administrador designado por el transmitente» -/
def administrator : Source → Administrator
  | .ordinary => .parents
  | .givenWithOtherAdministrator => .namedByGiver
  | .parentShutOut => .namedElseOtherParentElseCourt
  | .earnedByChildOfSixteen => .childWithParentsForMore

/-! ## The leave and the money -/

/-- What the leave of the court covers. -/
structure CourtLeave where
  /-- Not one act, but a series of the same kind or of the same business. -/
  forSeries : Bool
  /-- Its marks are described. The rule on series is written for a curator, and reaches a guardian of a minor by reference. -/
  marksDescribed : Bool
  /-- Purpose for which the money was to be used, if the leave names one. -/
  purposeNamed : Bool
  deriving DecidableEq, Repr

/-- Whether a further order of the same kind is covered by it. For parents no text foresees a leave for a series: `none`. [CC art. 288] «podrá autorizar al curador la realización de una pluralidad de actos de la misma naturaleza o referidos a la misma actividad económica, especificando las circunstancias y características fundamentales de dichos actos.» -/
def CourtLeave.coversNext (l : CourtLeave) (askedByParents sameKind : Bool) : Option Bool :=
  if !sameKind then some false else if askedByParents then none else some (l.forSeries && l.marksDescribed)

/-- What the request must hold. [L:2015:15 art. 63] «deberá expresarse el motivo del acto o negocio de que se trate, y se razonará la necesidad, utilidad o conveniencia del mismo; se identificará con precisión el bien o derecho a que se refiera; y se expondrá, en su caso, la finalidad a que deba aplicarse la suma que se obtenga.» -/
def requestComplete (reasonsGiven securitiesIdentified purposeStated moneyWillCome : Bool) : Bool := reasonsGiven && securitiesIdentified && (purposeStated || !moneyWillCome)

/-- Where the proceeds may go. -/
inductive Use where
  /-- As the leave says. -/
  | asTheLeaveSays
  /-- To the household where the child lives. -/
  | household
  /-- For the representative himself. -/
  | representative
  /-- On the account of the owner. -/
  | keptForOwner
  deriving DecidableEq, Repr

/-- Whether the use is allowed. The price of the securities is capital: only the fruits (dividends, interest) of the child who lives with the parents may go to the household.
[L:2015:15 art. 66] «El Juez podrá adoptar las medidas necesarias para asegurar que la cantidad obtenida por el acto de enajenación o gravamen, así como por la realización del negocio o contrato autorizado se aplique a la finalidad en atención a la que se hubiere concedido la autorización.»
[CC art. 165] «Pertenecen siempre al hijo no emancipado los frutos de sus bienes» «los padres podrán destinar los del menor que viva con ambos o con uno sólo de ellos, en la parte que le corresponda, al levantamiento de las cargas familiares»
[CC art. 165] «Se exceptúan los frutos de los bienes a que se refieren los números 1 y 2 del artículo anterior y los de aquellos donados o dejados a los hijos especialmente para su educación o carrera, pero si los padres carecieren de medios podrán pedir al Juez que se les entregue la parte que en equidad proceda.» `excepted`: such goods, without an order of the court. -/
def useAllowed (u : Use) (fruits livesWithParent excepted : Bool) : Bool :=
  match u with
  | .asTheLeaveSays | .keptForOwner => true
  | .household => fruits && livesWithParent && !excepted
  | .representative => false

/-- Whether the bank must see that the money is used as said. The act gives the measures to the judge; no text read here lays a duty on the bank: `none` unless the leave itself orders something of it. -/
def bankMustWatchUse (leaveOrdersIt : Bool) : Option Bool := if leaveOrdersIt then some true else none

/-- Whether the bank may ask for a leave that the code does not ask for. No text read here gives it that right, and none forbids it in so many words: `none`. Where the code does ask, the bank may of course want to see it. -/
def bankMayAskForLeave (a : Actor) (o : Order) : Option Bool :=
  match needsCourt a o with
  | some true => some true
  | _ => none

/-- Before the decision the prosecutor and the person are heard; a child who has turned twelve always, as in `ActsForOthers`: [LO:1996:1 art. 9] «Se considera, en todo caso, que tiene suficiente madurez cuando tenga doce años cumplidos.» [CC art. 290] «la autoridad judicial oirá al Ministerio Fiscal y a la persona con medidas de apoyo» [L:2015:15 art. 64] «al menor que tenga suficiente madurez y, en todo caso, cuando sea mayor de doce años.» -/
def childHeard (age : Nat) (mature : Bool) : Bool := mature || decide (12 ≤ age)

/-! ## Securities in a protected estate (*patrimonio protegido*) -/

/-- Who set it up. -/
inductive Founder where
  | beneficiaryHimself
  /-- Parents or others. -/
  | others
  deriving DecidableEq, Repr

/-- Whether the deed rules what the administrator may sell. If the beneficiary set it up, yes; else the deed too, but the court may add support or safeguards. The article has no list of acts for the court; whether the list of article 287 applies besides the deed is not said, though its paragraph 3 supposes that an authorisation can be needed: `none`.
[L:2003:41 art. 5] «se sujetará a las reglas establecidas en el documento público de constitución.» «las reglas de administración quedarán sujetas a lo dispuesto en el documento público de constitución o aportación, pudiendo establecerse los apoyos o salvaguardas que se consideren convenientes» «No obstante lo dispuesto en el apartado anterior, los constituyentes o el administrador podrán instar al Ministerio Fiscal que solicite de la autoridad judicial competente la excepción de la autorización judicial en determinados supuestos» -/
def administratorNeedsCourt (f : Founder) (deedFreesTheAct : Bool) : Option Bool :=
  match f with
  | .beneficiaryHimself => if deedFreesTheAct then some false else none
  | .others => none

/-- What the proceeds may serve: the vital needs of the beneficiary or keeping the estate productive; spending its money for his needs is no act of disposal. [L:2003:41 art. 5] «deberán destinarse a la satisfacción de las necesidades vitales de su beneficiario o al mantenimiento de la productividad del patrimonio protegido.» «no se considerarán actos de disposición el gasto de dinero y el consumo de bienes fungibles integrados en el patrimonio protegido, cuando se hagan para atender las necesidades vitales de la persona beneficiaria.» «En ningún caso será necesaria la subasta pública» -/
def protectedUseAllowed (vitalNeeds keepsProductive : Bool) : Bool := vitalNeeds || keepsProductive

/-! ## Theorems -/

/-- The table agrees with the general list for parents and guardians. -/
theorem agrees_with_general_lists (s : Bool) :
    (needsCourt (.parents s) (.sell .listed .denied) = some (parentsNeed s false (.sellOrCharge .listedSecurities) == .court)) ∧
    (needsCourt (.parents s) (.sell .listed .established) = some (parentsNeed s true (.sellOrCharge .listedSecurities) == .court)) ∧
    (needsCourt .guardianOfMinor (.sell .listed .denied) = some (guardianNeeds (.sellOrCharge .listedSecurities) == .court)) ∧
    (needsCourt .guardianOfMinor (.sell .unlisted .denied) = some (guardianNeeds (.sellOrCharge .unlistedSecurities) == .court)) := by cases s <;> decide

/-- FINDING: for the same shares on the exchange, parents need a court or a safe reinvestment, a guardian and a representing curator need nothing, and a son who looks after his mother in fact and acts for her needs the court for all but small things. The closest are the most watched. -/
theorem same_shares_three_answers :
    needsCourt (.parents false) (.sell .listed .denied) = some true ∧ needsCourt .guardianOfMinor (.sell .listed .denied) = some false ∧
    needsCourt (.representingCurator false) (.sell .listed .denied) = some false ∧ needsCourt (.guardianInFact false false) (.sell .listed .denied) = some true := by decide

/-- FINDING: parents who sell bonds to pay a debt of the child need the court, parents who sell them to buy other safe ones do not; but parents may put all savings of the child in shares without asking anybody, for buying is in no list. -/
theorem buying_is_free (w : Paper) :
    needsCourt (.parents false) (.buy w) = some false ∧ needsCourt .guardianOfMinor (.buy w) = some false ∧
    needsCourt (.parents false) (.sell w .denied) = some true := ⟨rfl, rfl, rfl⟩

/-- Reinvestment does not help a pledge, nor any act of a guardian on unlisted shares. -/
theorem reinvestment_only_for_parents_sales (w : Paper) (f : Finding) :
    needsCourt (.parents false) (.pledge w) = some true ∧ needsCourt .guardianOfMinor (.sell .unlisted f) = some true := by cases f <;> exact ⟨rfl, rfl⟩

/-- FINDING: whether a fund unit is an unlisted security in the sense of article 287 is not settled by the code. The regulation of funds treats units with daily redemption as listed, but only for rules on what a body may invest in: [RD:2012:1082 art. 4] «tengan la consideración de valores admitidos a cotización a los efectos de aquellas disposiciones que regulen regímenes específicos de inversión.» The answer for a guardian or curator who redeems is open, while for parents any security counts. -/
theorem fund_units_open :
    needsCourt (.representingCurator false) (.sell .fundUnit .denied) = none ∧ needsCourt (.parents false) (.sell .fundUnit .denied) = some true := by decide

/-- The judgment can ask for more than the code: then even a purchase needs leave. -/
theorem judgment_adds_acts (o : Order) : needsCourt (.representingCurator true) o = some true := rfl

/-- The curator who only assists never goes to court for securities; the person himself decides. -/
theorem assisted_person_decides (o : Order) : needsCourt .assistingCurator o = some false := rfl

/-- The price of the shares may not pay the family's rent, the dividends may in part. -/
theorem capital_not_household (l e : Bool) : useAllowed .household false l e = false ∧ useAllowed .household true true false = true := by
  constructor <;> simp [useAllowed]

/-! ## Worked cases -/

/-- A father sells the listed shares of his daughter of ten and buys state bonds, held to be safe: no court. He pledges them for his own loan: court. -/
example : needsCourt (.parents false) (.sell .listed .established) = some false ∧ needsCourt (.parents false) (.pledge .listed) = some true := by decide

/-- A leave to a curator for the quarterly sale of unlisted shares to pay a home covers the next sale, but not a pledge. -/
example : (CourtLeave.mk true true true).coversNext false true = some true ∧ (CourtLeave.mk true true true).coversNext false false = some false := by decide

end SpanishLaw.Family.SecuritiesOfProtectedPersons
