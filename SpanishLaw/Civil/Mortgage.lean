import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Mortgage of land

What can be mortgaged, when a mortgage exists, what it covers, how much interest it secures, how it is enforced out of court and when the action
ends. The protection of natural persons who borrow on a home is in `Civil/MortgageCredit.lean`.

COVERS LH 104-157
LEFT OUT LH 113, 116, 148: value of additions made by a later owner; arrears and redemption of *censos*
LEFT OUT LH 107: conditions of the mortgage of a usufruct, a concession, a right of redemption, things in dispute; only what is mortgageable
LEFT OUT LH 114: default interest of loans on a home is in Civil/MortgageCredit.lean
LEFT OUT L:2000:1 693: read only for the sale for one unpaid instalment; the rest belongs to the court procedure
LEFT OUT LH 126, 127: position of the third holder of the land in the enforcement; only the order of the demands is modelled
LEFT OUT LH 129: conduct of the notarial sale, its suspension for an unfair clause, and the settlement of the debt; only when it is open
LEFT OUT LH 129-bis: early maturity of the loans of natural persons is in Civil/MortgageCredit.lean
LEFT OUT LH 130-136: work of the land registry and of the court in the enforcement
LEFT OUT LH 143, 154-156: notes in the registry; mortgages for bonds and bearer titles, and their cancellation
LEFT OUT LH 153: proof of the balance by a double booklet, and the procedure after the debtor objected
LEFT OUT LH 82: cancellation in general; only that of an old mortgage without its creditor is modelled
LEFT OUT RDL:2012:6 12: read only for the prices in the notarial sale of a home
LEFT OUT L:2000:1 670: read only for the lowest price of a habitual home in the auction by a court
-/

namespace SpanishLaw.Civil.Mortgage

open SpanishLaw.Core

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-! ## What can be mortgaged, and how -/

inductive Thing where
  | registrableLand
  | flatInCondominium
  | usufruct (legal ofWidowedSpouse : Bool)
  | bareOwnership
  /-- A right to use or to dwell (*uso*, *habitación*). -/
  | useOrDwelling
  | easement (togetherWithDominantLand ofWater : Bool)
  /-- Land already mortgaged; `pactAgainst`: the owner had promised not to mortgage it again. -/
  | mortgagedLand (pactAgainst : Bool)
  | voluntaryMortgageRight
  | movable
  deriving DecidableEq, Repr

/-- [LH art. 106] «Podrán ser hipotecados: Primero. Los bienes inmuebles susceptibles de inscripción. Segundo. Los derechos reales enajenables,
    con arreglo a las leyes, impuestos sobre los mismos bienes.»
    [LH art. 107] «Tercero. Los bienes anteriormente hipotecados, aunque lo estén con el pacto de no volverlos a hipotecar. Cuarto. El derecho de
    hipoteca voluntaria»
    [LH art. 108] «No se podrán hipotecar: Primero. Las servidumbres, a menos que se hipotequen juntamente con el predio dominante, y
    exceptuándose, en todo caso, la de aguas, la cual podrá ser hipotecada. Segundo. Los usufructos legales, excepto el concedido al cónyuge
    viudo por el Código Civil. Tercero. El uso y la habitación.» -/
def Thing.mortgageable : Thing → Bool
  | .registrableLand | .flatInCondominium | .bareOwnership | .voluntaryMortgageRight | .mortgagedLand _ => true
  | .usufruct legal widow => !legal || widow
  | .useOrDwelling | .movable => false
  | .easement withLand water => withLand || water

/-- The promise not to mortgage again does not stop the second mortgage. -/
theorem negative_pledge_is_powerless (p : Bool) : (Thing.mortgagedLand p).mortgageable = true := rfl

/-- Facts on which a voluntary mortgage depends. `agent`: who signs is an agent; `specialPower`: he has a special power for it. -/
structure Deed where
  publicDeed : Bool
  registered : Bool
  freeDisposalOrAuthorised : Bool
  agent : Bool
  specialPower : Bool
  deriving DecidableEq, Repr

/-- [LH art. 145] «Para que las hipotecas voluntarias queden válidamente establecidas, se requiere: Primero. Que se hayan constituido en
    escritura pública. Segundo. Que la escritura se haya inscrito en el Registro de la Propiedad.»
    [LH art. 138] «sólo podrán constituirlas quienes tengan la libre disposición de aquéllos o, en caso de no tenerla, se hallen autorizados para
    ello con arreglo a las leyes.»
    [LH art. 139] «podrán hacerlo por sí o por medio de apoderado, con poder especial bastante.»
    [LH art. 137] «Las hipotecas son voluntarias o legales.» A legal one is no mortgage either before its title is entered in the registry. -/
def Deed.valid (d : Deed) : Bool :=
  d.publicDeed && d.registered && d.freeDisposalOrAuthorised && (!d.agent || d.specialPower)

/-- Between the signature and the registry there is no mortgage yet. -/
theorem no_mortgage_before_registry (d : Deed) (h : d.registered = false) : d.valid = false := by simp [Deed.valid, h]

/-- An offer by the owner alone: whether he can have the entry cancelled without the consent of the person favoured.
    [LH art. 141] «Si no constare la aceptación después de transcurridos dos meses, a contar desde el requerimiento que a dicho efecto se haya
    realizado, podrá cancelarse la hipoteca a petición del dueño de la finca, sin necesidad del consentimiento de la persona a cuyo favor se
    constituyó.» -/
def ownerMayCancelOffer (accepted : Bool) (requestedOn : Option Date) (today : Date) : Bool :=
  !accepted && match requestedOn with
    | none => false
    | some r => decide (civilExpiry r (.months 2) < today)

/-! ## Who answers, and with what -/

/-- What the creditor can still ask of the other goods of the debtor when the land did not pay all.
    [LH art. 105] «La hipoteca podrá constituirse en garantía de toda clase de obligaciones y no alterará la responsabilidad personal ilimitada
    del deudor que establece el artículo mil novecientos once del Código Civil.»
    [LH art. 140] «No obstante lo dispuesto en el artículo ciento cinco, podrá válidamente pactarse en la escritura de constitución de la
    hipoteca voluntaria que la obligación garantizada se haga solamente efectiva sobre los bienes hipotecados. En este caso, la responsabilidad
    del deudor y la acción del acreedor, por virtud del préstamo hipotecario, quedarán limitadas al importe de los bienes hipotecados, y no
    alcanzarán a los demás bienes del patrimonio del deudor.» `limitedByDeed`: this pact is in the deed.
    Not modelled: what a special law takes off the rest after the enforcement against the habitual home (art. 579.2 of the procedure act) or by the
    code of good practice (Real Decreto-ley 6/2012); see `Civil/MortgageDebtors.lean`. -/
def personalRest (owed fromLand : NatCents) (limitedByDeed : Bool) : NatCents := if limitedByDeed then 0 else owed - fromLand

/-- Under the Ley Hipotecaria, land worth less than the debt ends it only if the deed says so. -/
theorem house_pays_all_only_by_pact (owed land : NatCents) (h : land < owed) (l : Bool) : personalRest owed land l = 0 ↔ l = true := by
  cases l <;> simp [personalRest] <;> cents

/-- Sale of the mortgaged land with the debt: whether the seller is free of it.
    [LH art. 118] «si el vendedor y el comprador hubieren pactado que el segundo se subrogará no sólo en las responsabilidades derivadas de la
    hipoteca, sino también en la obligación personal con ella garantizada, quedará el primero desligado de dicha obligación, si el acreedor
    prestare su consentimiento expreso o tácito.» The mortgage itself stays on the land: [LH art. 104] «cualquiera que sea su poseedor» -/
def sellerFree (buyerTookPersonalDebt creditorConsented : Bool) : Bool := buyerTookPersonalDebt && creditorConsented

/-- Order of the demands on enforcement against land that belongs to a third person. [LH art. 127] «éstos no podrán ser requeridos al pago, sino
    después de haberlo sido el deudor y no haberlo realizado.»
    [LH art. 126] «Requerido el tercer poseedor de uno de los dos modos expresados en el párrafo anterior, deberá verificar el pago del crédito
    con los intereses correspondientes, conforme a lo dispuesto en el artículo ciento catorce, o desamparar los bienes hipotecados.» -/
def thirdHolderMayBeAsked (debtorAsked debtorPaid : Bool) : Bool := debtorAsked && !debtorPaid

/-! ## What it covers -/

inductive Accessory where
  /-- Natural accretions. -/
  | accretion
  /-- Plantings, irrigation, repairs, raising of the building; not a new building where there was none. -/
  | improvement
  | newBuilding
  /-- Insurance money or other compensation for the land; `eventAfterMortgage`: the event came after the mortgage. -/
  | compensation (eventAfterMortgage : Bool)
  | expropriationPrice
  | fruits
  /-- Rents due and unpaid when the debt is enforced. -/
  | rentsDue
  /-- Movables placed there for good; `inseparable`: they cannot be removed without damage. -/
  | furniture (inseparable : Bool)
  /-- Animals of a farm, industry or leisure estate; `companion`: they are companion animals. -/
  | animals (companion : Bool)
  deriving DecidableEq, Repr

/-- Whether the mortgage reaches it. `pact`: the deed expressly extends the mortgage to it.
    [LH art. 109] «La hipoteca se extiende a las accesiones naturales, a las mejoras y al importe de las indemnizaciones concedidas o debidas al
    propietario por razón de los bienes hipotecados.»
    [LH art. 110] «Conforme a lo dispuesto en el artículo anterior, se entenderán hipotecados juntamente con la finca, aunque no se mencionen en
    el contrato, siempre que correspondan al propietario» «que no consistan en agregación de terrenos, excepto por accesión natural, o en nueva
    construcción de edificios donde antes no los hubiere.» «siempre que el siniestro o hecho que las motivare haya tenido lugar después de la
    constitución de la hipoteca y, asimismo, las procedentes de la expropiación de los inmuebles por causa de utilidad pública.»
    [LH art. 111] «Salvo pacto expreso o disposición legal en contrario, la hipoteca, cualquiera que sea la naturaleza y forma de la obligación
    que garantice, no comprenderá: Primero. Los animales colocados o destinados en una finca dedicada a la explotación ganadera, industrial o de
    recreo. No cabe el pacto de extensión de la hipoteca a los animales de compañía. Primero bis. Los objetos muebles que se hallen colocados
    permanentemente en la finca hipotecada, bien para su adorno, comodidad o explotación, o bien para el servicio de alguna industria, a no ser
    que no puedan separarse sin quebranto de la materia o deterioro del objeto. Segundo. Los frutos, cualquiera que sea la situación en que se
    encuentren. Tercero. Las rentas vencidas y no satisfechas al tiempo de exigirse el cumplimiento de la obligación garantizada.»
    Reading adopted: a new building can be included by pact, which art. 134 takes for granted: [LH art. 134] «se extiende por ley o por pacto a
    las nuevas edificaciones»; and so can compensation for an event before the mortgage. -/
def Accessory.covered (pact : Bool) : Accessory → Bool
  | .accretion | .improvement | .expropriationPrice => true
  | .newBuilding | .fruits | .rentsDue => pact
  | .compensation after => after || pact
  | .furniture inseparable => inseparable || pact
  | .animals companion => pact && !companion

/-- A dog cannot be mortgaged with the farm, a herd can. -/
theorem companion_animals_never (p : Bool) : (Accessory.animals true).covered p = false ∧ (Accessory.animals false).covered true = true := by
  cases p <;> decide

/-- A pact never narrows what the articles include and only adds to it. -/
theorem pact_only_adds (a : Accessory) (h : a.covered false = true) : a.covered true = true := by
  cases a <;> simp_all [Accessory.covered]

/-- Against a new owner the cover is smaller. [LH art. 112] «Cuando la finca hipotecada pasare a un tercer poseedor, no será extensiva la
    hipoteca a los muebles colocados permanentemente en los edificios, ni a las mejoras que no consistan en obras de reparación, seguridad o
    transformación, siempre que unos u otras se hayan costeado por el nuevo dueño, ni a los frutos pendientes y rentas vencidas que sean de la
    pertenencia del mismo.» `paidByNewOwner`: he paid for the thing, or it is his; `repairOrSafety`: the improvement is one of the three kinds.
    Reading adopted: a new building is an improvement that is none of the three; animals, which art. 111 has named apart from the movables since
    2022, still follow them here. -/
def Accessory.coveredAgainstNewOwner (pact paidByNewOwner repairOrSafety : Bool) (a : Accessory) : Bool :=
  a.covered pact && !(paidByNewOwner && match a with
    | .furniture _ | .animals _ | .newBuilding | .fruits | .rentsDue => true
    | .improvement => !repairOrSafety
    | .accretion | .compensation _ | .expropriationPrice => false)

/-- What a buyer builds or brings at his own cost stays his, even if the deed of the old owner covered new buildings. -/
theorem new_owner_keeps_his_building (pact r : Bool) : Accessory.newBuilding.coveredAgainstNewOwner pact true r = false := by
  cases pact <;> rfl

/-! ## Interest secured -/

/-- Greatest number of years of interest that a deed can secure. [LH art. 114] «En ningún caso podrá pactarse que la hipoteca asegure intereses
    por plazo superior a cinco años.» -/
def longestInterestYears : Nat := 5

/-- What the mortgage secures as interest where a third person would suffer. `past`: interest of each elapsed year, the latest first; `current`:
    the part of the running year that is due; `agreedYears`: a pact of the deed.
    [LH art. 114] «Salvo pacto en contrario, la hipoteca constituida a favor de un crédito que devengue interés no asegurará, con perjuicio de
    tercero, además del capital, sino los intereses de los dos últimos años transcurridos y la parte vencida de la anualidad corriente.»
    Reading adopted: a pact of more than five years counts as five; and the five years of the pact include the running one. -/
def interestSecured (past : List NatCents) (current : NatCents) (agreedYears : Option Nat) : NatCents :=
  match agreedYears with
  | none => (past.take 2).sum + current
  | some 0 => 0
  | some (n + 1) => (past.take (min n (longestInterestYears - 1))).sum + current

/-- Against the debtor himself the land answers for all the interest due.
    [LH art. 146] «El acreedor hipotecario podrá repetir contra los bienes hipotecados por el pago de los intereses vencidos, cualquiera que sea
    la época en que deba verificarse el reintegro del capital; mas si hubiere un tercero interesado en dichos bienes, a quien pueda perjudicar la
    repetición, no podrá exceder la cantidad que por ella se reclame de la garantizada con arreglo al artículo ciento catorce.»
    [LH art. 147] «La parte de intereses que el acreedor no pueda exigir por la acción real hipotecaria podrá reclamarla del obligado por la
    personal, siendo considerado respecto a ella, en caso de concurso, como acreedor escriturario y salvo lo dispuesto en el artículo ciento
    cuarenta.»
    [LH art. 115] «Para asegurar los intereses vencidos y no satisfechos que no estuvieren garantizados conforme al artículo anterior el acreedor
    podrá exigir del deudor ampliación de la hipoteca sobre los mismos bienes hipotecados. Esta ampliación no perjudicará en ningún caso los
    derechos reales inscritos con anterioridad a ella.» -/
def interestFromLand (past : List NatCents) (current : NatCents) (agreedYears : Option Nat) (thirdPersonHarmed : Bool) : NatCents :=
  if thirdPersonHarmed then interestSecured past current agreedYears else past.sum + current

private theorem take_sum_le (l : List Nat) (n : Nat) : (l.take n).sum ≤ l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
      cases n with
      | zero => simp
      | succ n => simp only [List.take_succ_cons, List.sum_cons]; have := ih n; omega

/-- A third person never fares worse than the debtor. -/
theorem third_person_is_spared (past : List NatCents) (c : NatCents) (a : Option Nat) :
    interestFromLand past c a true ≤ interestFromLand past c a false := by
  simp only [interestFromLand, ite_true, Bool.false_eq_true, ite_false]
  unfold interestSecured
  split
  · exact Nat.add_le_add_right (take_sum_le past 2) c
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (take_sum_le past _) c

/-- Six unpaid years of 1,000 euros and 500 of the running one: 2,500 against a later creditor, 4,500 at most by pact, 6,500 against the debtor. -/
theorem interest_example :
    let past := List.replicate 6 (euros 1000)
    interestSecured past (euros 500) none = euros 2500 ∧ interestSecured past (euros 500) (some 10) = euros 4500 ∧
    interestFromLand past (euros 500) none false = euros 6500 := by decide

/-! ## Several properties, division, partial payment -/

/-- Whether the deed must fix the part of the debt for which each property answers. [LH art. 119] «Cuando se hipotequen varias fincas a la vez
    por un solo crédito, se determinará la cantidad o parte de gravamen de que cada una deba responder.» -/
def distributionNeeded (properties : Nat) : Bool := decide (2 ≤ properties)

/-- What the creditor can take from one property. `share`: the part fixed for it, interest included; `wouldHarmThird`: a third person has a right in it.
    [LH art. 120] «Fijada en la inscripción la parte de crédito de que deba responder cada uno de los bienes hipotecados, no se podrá repetir
    contra ellos con perjuicio de tercero, sino por la cantidad a que respectivamente estén afectos y la que a la misma corresponda por razón de
    intereses, con arreglo a lo prescrito en los anteriores artículos.»
    [LH art. 121] «Lo dispuesto en el artículo anterior se entenderá sin perjuicio de que, si la hipoteca no alcanzare a cubrir la totalidad del
    crédito, pueda el acreedor repetir por la diferencia contra las demás fincas hipotecadas que conserve el deudor en su poder; pero sin
    prelación, en cuanto a dicha diferencia» -/
def claimOnProperty (credit share : NatCents) (wouldHarmThird : Bool) : NatCents := if wouldHarmThird then min credit share else credit

/-- After the division of one mortgaged property every part answers for all, unless both sides agree otherwise.
    [LH art. 123] «Si una finca hipotecada se dividiere en dos o más, no se distribuirá entre ellas el crédito hipotecario, sino cuando
    voluntariamente lo acordaren el acreedor y el deudor. No verificándose esta distribución, podrá repetir el acreedor por la totalidad de la
    suma asegurada contra cualquiera de las nuevas fincas»
    [LH art. 122] «La hipoteca subsistirá íntegra, mientras no se cancele, sobre la totalidad de los bienes hipotecados, aunque se reduzca la
    obligación garantizada» «pero sin perjuicio de lo que se dispone en los dos siguientes artículos.» -/
def claimOnPart (secured shareAgreed : NatCents) (bothAgreed : Bool) : NatCents := if bothAgreed then shareAgreed else secured

/-- Whether a partial payment frees one property.
    [LH art. 124] «Dividida la hipoteca constituida para la seguridad de un crédito entre varias fincas, y pagada la parte del mismo crédito con
    que estuviere gravada alguna de ellas, se podrá exigir por aquel a quien interese la cancelación parcial de la hipoteca en cuanto a la misma
    finca.» «el deudor elegirá la que haya de quedar libre.»
    [LH art. 125] «Cuando sea una la finca hipotecada, o cuando siendo varias no se haya señalado la responsabilidad de cada una, por ocurrir el
    caso previsto en el artículo ciento veintitrés, no se podrá exigir la liberación de ninguna parte de los bienes hipotecados, cualquiera que
    sea la del crédito que el deudor haya satisfecho.» -/
def partialRelease (share : Option NatCents) (paid : NatCents) : Bool :=
  match share with
  | none => false
  | some s => decide (s ≤ paid)

/-- The buyer of one flat of a block mortgaged as a whole gets no release by paying his part, however large, before the debt has been divided. -/
theorem undivided_debt_frees_nothing (paid : NatCents) : partialRelease none paid = false := rfl

/-- More paid never frees less. -/
theorem release_mono (s : Option NatCents) {a b : NatCents} (h : a ≤ b) (r : partialRelease s a = true) : partialRelease s b = true := by
  cases s with
  | none => exact r
  | some s => simp only [partialRelease, decide_eq_true_eq] at *; exact Nat.le_trans r h

/-! ## Obligations of a special kind -/

/-- From when the mortgage works against third persons, for a future debt or one under a suspensive condition. The conditions must be in the registry.
    [LH art. 142] «surtirá efecto, contra tercero, desde su inscripción, si la obligación llega a contraerse o la condición a cumplirse.» -/
def effectFrom (registeredOn : Date) (debtAroseOrConditionMet : Bool) : Option Date := if debtAroseOrConditionMet then some registeredOn else none

/-- A payment, extension, waiver, novation or settlement that the registry does not show.
    [LH art. 144] «Todo hecho o convenio entre las partes, que pueda modificar o destruir la eficacia de una obligación hipotecaria anterior,
    como el pago, la compensación, la espera, el pacto o promesa de no pedir, la novación del contrato primitivo y la transacción o compromiso,
    no surtirá efecto contra tercero, como no se haga constar en el Registro» -/
def changeWorksAgainst (thirdPerson inRegistry : Bool) : Bool := !thirdPerson || inRegistry

/-- Assignment of a claim secured by mortgage: whether the mortgage passes.
    [LH art. 149] «El crédito o préstamo garantizado con hipoteca podrá cederse en todo o en parte de conformidad con lo dispuesto en el artículo
    1.526 del Código Civil. La cesión de la titularidad de la hipoteca que garantice un crédito o préstamo deberá hacerse en escritura pública e
    inscribirse en el Registro de la Propiedad. El deudor no quedará obligado por dicho contrato a más que lo estuviere por el suyo. El
    cesionario se subrogará en todos los derechos del cedente.»
    [LH art. 150] «Cuando la hipoteca se hubiere constituido para garantizar obligaciones transferibles por endoso o títulos al portador, el
    derecho hipotecario se entenderá transferido, con la obligación o con el título sin necesidad de dar de ello conocimiento al deudor ni de
    hacerse constar la transferencia en el Registro.»
    [LH art. 152] «Los derechos o créditos asegurados con hipoteca legal no podrán cederse sino cuando haya llegado el caso de exigir su
    importe.» If notice to the debtor was due and was not given, the assignor bears the harm: [LH art. 151] «será el cedente responsable de los
    perjuicios que pueda sufrir el cesionario» -/
def mortgagePasses (negotiableTitle publicDeed registered legalMortgage alreadyDue : Bool) : Bool :=
  (!legalMortgage || alreadyDue) && (negotiableTitle || (publicDeed && registered))

/-- Mortgage for a current account of credit: what the deed must fix.
    [LH art. 153] «Podrá constituirse hipoteca en garantía de cuentas corrientes de crédito, determinándose en la escritura la cantidad máxima de
    que responda la finca y el plazo de duración, haciendo constar si éste es o no prorrogable, y, caso de serlo, la prórroga posible y los
    plazos de liquidación de la cuenta.» -/
def accountDeedComplete (maximumFixed termFixed saysWhetherExtendable extendable extensionAndSettlementFixed : Bool) : Bool :=
  maximumFixed && termFixed && saysWhetherExtendable && (!extendable || extensionAndSettlementFixed)

/-- What the land pays of the balance. [LH art. 153] «podrá utilizar la acción hipotecaria para su cobro en la parte que no exceda de la cantidad
    asegurada con la hipoteca» -/
def accountClaim (balance maximum : NatCents) : NatCents := min balance maximum

/-- Last day for the debtor to object to the balance certified by a bank. [LH art. 153] «No obstante, en las cuentas corrientes abiertas por los
    Bancos, Cajas de Ahorro y Sociedades de crédito debidamente autorizadas, podrá convenirse que, a los efectos de proceder ejecutivamente, el
    saldo puede acreditarse mediante una certificación de la Entidad acreedora. En este caso, para proceder a la ejecución se notificará,
    judicial o notarialmente, al deudor un extracto de la cuenta, pudiendo éste alegar en la misma forma, dentro de los ocho días siguientes,
    error o falsedad.» Reading adopted: calendar days, as in civil law; the notice comes before any lawsuit. -/
def objectionBy (notified : Date) : Date := civilExpiry notified (.days 8)

/-- Mortgage up to a maximum for several debts, present or future, without a novation of each. `financial`: the creditor is one of the financial
    entities named by reference to Ley 2/1981; `publicTaxOrSocialSecurity`: an administration with claims for taxes or social security.
    [LH art. 153-bis] «También podrá constituirse hipoteca de máximo: a) a favor de las entidades financieras a las que se refiere el artículo 2
    de la Ley 2/1981, de 25 de marzo, de regulación del mercado hipotecario, en garantía de una o diversas obligaciones, de cualquier clase,
    presentes y/o futuras, sin necesidad de pacto novatorio de las mismas, b) a favor de las administraciones públicas titulares de créditos
    tributarios o de la Seguridad Social» -/
def globalMortgageOpenTo (financial publicTaxOrSocialSecurity : Bool) : Bool := financial || publicTaxOrSocialSecurity

/-- What the deed and the entry of such a mortgage must say. [LH art. 153-bis] «Será suficiente que se especifiquen en la escritura de constitución
    de la hipoteca y se hagan constar en la inscripción de la misma: su denominación y, si fuera preciso, la descripción general de los actos
    jurídicos básicos de los que deriven o puedan derivar en el futuro las obligaciones garantizadas; la cantidad máxima de que responde la
    finca; el plazo de duración de la hipoteca, y la forma de cálculo del saldo final líquido garantizado.» -/
def globalDeedComplete (obligationsNamed maximumFixed termFixed balanceMethodFixed : Bool) : Bool :=
  obligationsNamed && maximumFixed && termFixed && balanceMethodFixed

/-- Without a greatest amount or without a term neither the global mortgage nor the one for an account is complete. -/
theorem maximum_and_term_always (a b c d : Bool) (h : (a && b) = false) :
    globalDeedComplete c a b d = false ∧ accountDeedComplete a b c d d = false := by
  cases a <;> cases b <;> simp_all [globalDeedComplete, accountDeedComplete]

/-- Mortgage for a rent or periodic payments: from which day the owner can ask for its cancellation. `lastDueByRegistry`: when, by the registry,
    the last payment was due.
    [LH art. 157] «Salvo pacto en contrario, transcurridos seis meses desde la fecha en que, a tenor de lo consignado en el Registro, debiera
    haberse satisfecho la última pensión o prestación, el titular del inmueble podrá solicitar la cancelación de la hipoteca, siempre que no
    conste asiento alguno que indique haberse modificado el contrato o formulado reclamación contra el deudor» -/
def rentMortgageCancellable (lastDueByRegistry today : Date) (changeOrClaimEntered pactAgainst : Bool) : Bool :=
  !changeOrClaimEntered && !pactAgainst && decide (civilExpiry lastDueByRegistry (.months 6) < today)

/-- Damage to the land by its owner. [LH art. 117] «Cuando la finca hipotecada se deteriorare, disminuyendo de valor, por dolo, culpa o voluntad
    del dueño, podrá el acreedor hipotecario solicitar del Juez» An accident gives him nothing under this article. -/
def protectionOpen (ownerAtFault valueFell securityFearedInsufficient : Bool) : Bool := ownerAtFault && valueFell && securityFearedInsufficient

/-! ## End of the action, and cancellation of an old mortgage -/

/-- Last day of the action on the mortgage. [LH art. 128] «La acción hipotecaria prescribirá a los veinte años, contados desde que pueda ser
    ejercitada.»
    [CC art. 1964] «La acción hipotecaria prescribe a los veinte años.» -/
def actionEnds (exercisable : Date) : Date := civilExpiry exercisable (.years 20)

/-- Last day of the personal action for the same debt. [CC art. 1964] «Las acciones personales que no tengan plazo especial prescriben a los
    cinco años desde que pueda exigirse el cumplimiento de la obligación.» For actions born before 7 October 2015 see `Civil/Limitation.lean`. -/
def personalActionEnds (due : Date) : Date := civilExpiry due (.years 5)

/-- FINDING: the action on the mortgage outlives the personal action for the debt that it secures by fifteen years, if nothing interrupts them and
    the debt has no special term: the action for a debt due on 1 March 2026 ends on 1 March 2031, that on the land on 1 March 2046. No article
    covered here says what the land still secures in between. -/
theorem mortgage_outlives_debt :
    personalActionEnds ⟨2026, 3, 1⟩ = ⟨2031, 3, 1⟩ ∧ actionEnds ⟨2026, 3, 1⟩ = ⟨2046, 3, 1⟩ := by decide

/-- After which day the holder of a right in the land can have the entry of an old mortgage cancelled without the creditor. `shorterAgreed`: a
    shorter time agreed on when the mortgage was made. The registry must not show within the year that the mortgage was renewed, interrupted or
    enforced.
    [LH art. 82] «podrá procederse a la cancelación» «de hipotecas en garantía de cualquier clase de obligación, para las que no se hubiera
    pactado un plazo concreto de duración, cuando haya transcurrido el plazo señalado en la legislación civil aplicable para la prescripción de
    la acciones derivadas de dichas garantías o el más breve que a estos efectos se hubiera estipulado al tiempo de su constitución, contados
    desde el día en que la prestación cuyo cumplimiento se garantiza debió ser satisfecha en su totalidad según el Registro, siempre que dentro
    del año siguiente no resulte del mismo que han sido renovadas, interrumpida la prescripción o ejecutada debidamente la hipoteca.» -/
def cancellableAfter (lastPaymentDue : Date) (shorterAgreed : Option Nat) : Date :=
  ((civilExpiry lastPaymentDue (.years (min 20 (shorterAgreed.getD 20)))).addYears 1)

/-- The registry lags the action by one year, for land paid off by 1 March 2005 until 1 March 2026. -/
theorem old_mortgage_example :
    cancellableAfter ⟨2005, 3, 1⟩ none = ⟨2026, 3, 1⟩ ∧ actionEnds ⟨2005, 3, 1⟩ = ⟨2025, 3, 1⟩ := by decide

/-! ## Sale before a notary -/

/-- What the deed says on the sale out of court. -/
structure SaleClause where
  agreedInDeed : Bool
  /-- The clause stands apart from the others. -/
  separate : Bool
  /-- The clause says whether the home is the habitual one, or what is mortgaged is no home. -/
  statesUseOfHome : Bool
  amountFixedAtStart : Bool
  /-- The value for the auction in the notarial sale, and the one set for the enforcement in court. -/
  valueForNotary : NatCents
  valueForCourt : Option NatCents
  /-- The appraisal made under the mortgage market rules, if there was one. The article still names Ley 2/1981, repealed; such references count as
      made to Real Decreto-ley 24/2021 (its sixth final provision). -/
  appraisal : Option NatCents
  deriving DecidableEq, Repr

/-- Whether the creditor can sell through a notary for a default in capital or interest.
    [LH art. 129] «siempre que se hubiera pactado en la escritura de constitución de la hipoteca sólo para el caso de falta de pago del capital o
    de los intereses de la cantidad garantizada.» «El valor en que los interesados tasen la finca para que sirva de tipo en la subasta no podrá
    ser distinto del que, en su caso, se haya fijado para el procedimiento de ejecución judicial directa, ni podrá en ningún caso ser inferior al
    valor señalado en la tasación que, en su caso, se hubiere realizado en virtud de lo previsto en la Ley 2/1981, de 25 de marzo, de regulación
    del mercado hipotecario.» «deberá constar separadamente de las restantes estipulaciones de la escritura y deberá señalar expresamente el
    carácter, habitual o no, que pretenda atribuirse a la vivienda que se hipoteque.» «La venta extrajudicial sólo podrá aplicarse a las
    hipotecas constituidas en garantía de obligaciones cuya cuantía aparezca inicialmente determinada» -/
def SaleClause.opens (c : SaleClause) (defaultInCapitalOrInterest : Bool) : Bool :=
  defaultInCapitalOrInterest && c.agreedInDeed && c.separate && c.statesUseOfHome && c.amountFixedAtStart &&
    (match c.valueForCourt with | none => true | some v => c.valueForNotary == v) &&
    (match c.appraisal with | none => true | some a => decide (a ≤ c.valueForNotary))

/-- Lowest value for the auction in the enforcement by a court. [L:2000:1 art. 682] «no podrá ser inferior, en ningún caso, al 75 por cien del
    valor señalado en la tasación que, en su caso, se hubiere realizado» -/
def courtValueAllowed (value appraisal : NatCents) : Bool := decide (appraisal * 75 ≤ value * 100)

/-- FINDING: the two floors do not fit together. For the court the deed can set the value at 75 per cent of the appraisal; for the notary it must
    reach the whole appraisal and also be the same as for the court. So a deed that uses the freedom of art. 682 of the procedure act shuts out
    the notarial sale, whatever else it says. -/
theorem lower_court_value_shuts_notarial_sale (c : SaleClause) (d : Bool) (v a : NatCents) (h : c.valueForCourt = some v) (k : c.appraisal = some a)
    (low : v < a) : c.opens d = false := by
  unfold SaleClause.opens
  rw [h, k]
  by_cases e : c.valueForNotary = v
  · have : ¬ a ≤ c.valueForNotary := by rw [e]; exact Nat.not_le.mpr low
    simp [this]
  · simp [e]

/-- An appraisal of 200,000 euros and a value of 150,000 in the deed: allowed for the court. -/
theorem court_floor_example : courtValueAllowed (euros 150000) (euros 200000) = true ∧ courtValueAllowed (euros 149999) (euros 200000) = false := by decide

/-! ### Price in the notarial sale of the habitual home

Reading adopted: art. 12 of Real Decreto-ley 6/2012, never repealed, still fixes at what price the home is awarded, although a later text says of
the auction:
[LH art. 129] «Los tipos en la subasta y sus condiciones serán, en todo caso, los determinados por la Ley de Enjuiciamiento Civil.» If the prices of
that act (art. 670) count among these conditions, the definitions of this section do not apply. -/

/-- What becomes of the best bid. -/
inductive BidOutcome where
  | awarded
  /-- The debtor has ten days for a better bidder, then the creditor five days to take the home for at least 60 per cent of the value. -/
  | betterBidderThenCreditor
  deriving DecidableEq, Repr

/-- [RDL:2012:6 art. 12] «si se presentaran posturas por un importe igual o superior al 70 por cien del valor por el que el bien hubiera salido a
    subasta, se entenderá adjudicada la finca a quien presente la mejor postura.» «Cuando la mejor postura presentada fuera inferior al 70 por
    cien del tipo señalado para la subasta, podrá el deudor presentar, en el plazo de diez días, tercero que mejore la postura» -/
def onBestBid (bid value : NatCents) : BidOutcome := if value * 70 ≤ bid * 100 then .awarded else .betterBidderThenCreditor

/-- Whether the person brought by the debtor is good enough. [RDL:2012:6 art. 12] «ofreciendo cantidad superior al 70 por cien del valor de
    tasación o que, aun inferior a dicho importe, resulte suficiente para lograr la completa satisfacción del derecho del ejecutante.» -/
def broughtBidderAccepted (offer value owed : NatCents) : Bool := decide (value * 70 < offer * 100) || decide (owed ≤ offer)

/-- Lowest price at which the creditor can take the home, also when nobody bid.
    [RDL:2012:6 art. 12] «el acreedor podrá pedir, dentro del término de cinco días, la adjudicación de la finca o fincas por importe igual o
    superior al 60 por cien del valor de tasación.» -/
def creditorPriceAllowed (price value : NatCents) : Bool := decide (value * 60 ≤ price * 100)

/-- Whether the best bid below 70 per cent wins when neither debtor nor creditor used his right.
    [RDL:2012:6 art. 12] «siempre que la cantidad que haya ofrecido supere el 50 por cien del valor de tasación o, siendo inferior, cubra, al
    menos, la cantidad reclamada por todos los conceptos.»
    Reading adopted: a bid of exactly 50 per cent, which neither exceeds nor is below, wins only if it covers the claim. -/
def lowBidWins (bid value claimed : NatCents) : Bool := decide (value * 50 < bid * 100) || decide (claimed ≤ bid)

/-- FINDING (on the reading adopted for this section): a bid of exactly 70 per cent wins at the auction, but the same sum from the person whom the
    debtor brings afterwards is refused if the debt is higher: [RDL:2012:6 art. 12] says «igual o superior al 70 por cien» in its first paragraph and «superior al 70 por cien» in its
    second. -/
theorem seventy_per_cent_counts_only_once :
    onBestBid (euros 70000) (euros 100000) = .awarded ∧ broughtBidderAccepted (euros 70000) (euros 100000) (euros 90000) = false := by decide

/-- Whether a court could approve the same bid for the habitual home, whoever makes it.
    [L:2000:1 art. 670] «Tratándose de la vivienda habitual del deudor, no se aprobará el remate por cantidad inferior al 70 por 100 de su valor de
    subasta, salvo que se haga por la cantidad que se le deba al ejecutante por todos los conceptos. En este caso, no se podrá aprobar el remate
    de la vivienda por menos del 60 por 100 de ese valor.» -/
def courtWouldApprove (bid value claimed : NatCents) : Bool :=
  decide (value * 70 ≤ bid * 100) || (decide (claimed ≤ bid) && decide (value * 60 ≤ bid * 100))

/-- FINDING (on the reading adopted for this section): the home is worse protected before the notary than before the court. A bid of 51 per cent, or
    one of any size that covers the claim, wins before the notary; a court may not approve it. -/
theorem home_goes_cheaper_before_notary :
    lowBidWins (euros 51000) (euros 100000) (euros 90000) = true ∧ courtWouldApprove (euros 51000) (euros 100000) (euros 90000) = false ∧
    lowBidWins (euros 30000) (euros 100000) (euros 30000) = true ∧ courtWouldApprove (euros 30000) (euros 100000) (euros 30000) = false := by decide

/-! ## References that lead nowhere -/

/-- Number of paragraphs of the articles of this title in their present wording, as far as others refer to them.
    [LH art. 135] «El Registrador deberá comunicar al Juzgado o Tribunal ante quien se sustancie un procedimiento ejecutivo, incluso cuando
    recaiga directamente sobre bienes hipotecados, la extensión de ulteriores asientos que puedan afectar a la ejecución.» This is its whole
    text. -/
def paragraphsOf135 : Nat := 1

/-- FINDING: art. 127 sends the sale for one unpaid instalment to a paragraph that no longer exists since the reform of 2000. What the buyer must
    do with the instalments not yet due has to be taken from art. 693 of the procedure act. [LH art. 127] «se practicará lo dispuesto en el
    párrafo segundo del artículo ciento treinta y cinco.»
    [L:2000:1 art. 693] «se verificará la venta y se transferirá la finca al comprador con la hipoteca correspondiente a la parte del crédito que
    no estuviere satisfecha.» -/
theorem second_paragraph_of_135_is_missing : ¬ 2 ≤ paragraphsOf135 := by decide

end SpanishLaw.Civil.Mortgage
