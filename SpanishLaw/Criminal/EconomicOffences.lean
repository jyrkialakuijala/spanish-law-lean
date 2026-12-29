import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Criminal.Extinction

/-!
# Offences against property, creditors, companies and markets; receiving and money laundering

The thresholds in euros, exactly, and what follows for class and limitation. The Treasury and social security are in `Tax/TaxOffences`, work, environment and public office in `Criminal/PublicOffences`, corrupt agreements in `Criminal/ForbiddenAgreements`.

COVERS LO:2026:1 dt-unica
COVERS LO:1995:10 234, 235, 240-242, 248-254, 257-259, 259-bis, 263, 267, 268, 270, 278-280, 290-292, 294, 298, 301, 302
LEFT OUT LO:1995:10 242, 243, 245, 254, 258, 259, 263, 270, 278, 284, 285, 290, 294, 298, 301, 302, 304-bis: further forms, accessory measures and other paragraphs beyond the words quoted
LEFT OUT LO:1995:10 258-bis: use of seized goods held on deposit
LEFT OUT LO:1995:10 251-bis, 258-ter: penalties of companies, in Criminal/CorporateLiability
-/

namespace SpanishLaw.Criminal.EconomicOffences

open SpanishLaw.Core SpanishLaw.Criminal.Punishment SpanishLaw.Criminal.Extinction

/-- The penalties of a provision. The list does not tell penalties imposed together from those among which the court chooses; class and limitation look at the most serious in both cases. -/
abbrev Penalties := List (Kind × Range)

private def p (a b : Nat) : Kind × Range := (.prison, .ofMonths a b)
private def f (a b : Nat) : Kind × Range := (.fine, .ofMonths a b)

/-- The upper half of every penalty. -/
def upper (ps : Penalties) : Penalties := ps.map (fun q => (q.1, upperHalf q.2))

/-! ## Theft -/

/-- Whether the rules on repeated small theft and fraud, telephones and farms, in force since 10 April 2026, judge an offence. `milder`: they are better for the accused than the old ones.
    [LO:2026:1 art. dt-unica] «Los delitos cometidos hasta el día de la entrada en vigor de esta ley orgánica se juzgarán conforme a la legislación penal vigente en el momento de su comisión. No obstante lo anterior, se aplicará esta ley orgánica, una vez que entre en vigor, si sus disposiciones son más favorables para el reo»
    Reading adopted: the day of entry into force itself still belongs to the old law. The definitions below state the new law only. -/
def reformOf2026Applies (offence : Date) (milder : Finding) : Prop := (⟨2026, 4, 10⟩ : Date) < offence ∨ milder.isEstablished = true
instance (d : Date) (f : Finding) : Decidable (reformOf2026Applies d f) := inferInstanceAs (Decidable (_ ∨ _))

/-- The theft of a telephone in March 2026 is not judged by the harsher new rule, whenever the trial is. -/
theorem march_telephone_under_old_law : ¬ reformOf2026Applies ⟨2026, 3, 20⟩ .denied ∧ reformOf2026Applies ⟨2026, 4, 11⟩ .denied := by decide

/-- Final convictions, not cancelled nor due to be cancelled, for offences of the same nature. -/
structure Priors where
  light : Nat
  /-- Less grave or grave. -/
  greater : Nat
  deriving DecidableEq, Repr

/-- The four hundred euros that divide light property offences from the others. -/
def smallAmount : NatCents := euros 400

structure Theft where
  value : NatCents
  /-- Circumstances 1 to 6 and 8 to 10 of art. 235.1. -/
  listed : Nat
  alarmDisabled : Bool
  priors : Priors
  deriving DecidableEq, Repr

/-- How many circumstances of art. 235 there are.
    [LO:1995:10 art. 235] «Cuando al delinquir el culpable hubiera sido condenado ejecutoriamente por al menos tres delitos menos graves o graves comprendidos en este título, siempre que sean de la misma naturaleza. No se tendrán en cuenta los antecedentes cancelados o que debieran serlo.» «Cuando los objetos sustraídos fueran
    teléfonos móviles.» «no se considerarán incluidos los que se encuentren a la venta, almacén o exposición en establecimientos comerciales» «Cuando se trate de productos agrarios o ganaderos, o de los instrumentos o medios que se utilizan para su obtención, siempre que el delito se cometa en explotaciones agrícolas o ganaderas, y el valor de lo
    sustraído exceda de 400 euros.» -/
def Theft.grounds (t : Theft) : Nat := t.listed + (if 3 ≤ t.priors.greater then 1 else 0)

/-- [LO:1995:10 art. 234] «será castigado, como reo de hurto, con la pena de prisión de seis a dieciocho meses si la cuantía de lo sustraído excediese de 400 euros. 2. Se impondrá la pena de multa de uno a tres meses si la cuantía de lo sustraído no excediese de 400 euros, salvo si concurriere alguna de las circunstancias del artículo 235. No obstante, en el
    caso de que el culpable hubiera sido condenado ejecutoriamente al menos por tres delitos de la misma naturaleza, comprendidos en este Título, y siendo al menos uno de ellos leve, se impondrá la pena prevista en el apartado 1 de este artículo. No se tendrán en cuenta los antecedentes penales cancelados o que debieran serlo. 3. Las penas establecidas en los
    apartados anteriores se impondrán en su mitad superior cuando en la comisión del hecho se hubieran neutralizado, eliminado o inutilizado, por cualquier medio, los dispositivos de alarma o seguridad instalados en las cosas sustraídas.»
    [LO:1995:10 art. 235] «El hurto será castigado con la pena de prisión de uno a tres años» «La pena señalada en el apartado anterior se impondrá en su mitad superior cuando concurrieran dos o más de las circunstancias previstas en el mismo.» -/
def Theft.penalties (t : Theft) : Penalties :=
  if 2 ≤ t.grounds then upper [p 12 36]
  else if t.grounds = 1 then [p 12 36]
  else
    let base := if smallAmount < t.value ∨ (3 ≤ t.priors.light + t.priors.greater ∧ 1 ≤ t.priors.light) then [p 6 18] else [f 1 3]
    if t.alarmDisabled then upper base else base

/-- Exactly 400 euros is a light offence, a cent more is not. A third light conviction turns the next small theft into prison; a telephone of any value taken from its user, not from a shop, means at least a year. -/
theorem theft_cases :
    offenceClassOf (Theft.penalties ⟨euros 400, 0, false, ⟨0, 0⟩⟩) = some .light ∧ offenceClassOf (Theft.penalties ⟨euros 400 + 1, 0, false, ⟨0, 0⟩⟩) = some .lessGrave
    ∧ Theft.penalties ⟨euros 10, 0, false, ⟨3, 0⟩⟩ = [p 6 18] ∧ Theft.penalties ⟨euros 50, 1, false, ⟨0, 0⟩⟩ = [p 12 36] := by decide

/-! ## Robbery -/

/-- Force on things to get in or out, or violence or intimidation against persons. -/
inductive RobberyPlace where | elsewhere | dwellingOrOpenPremises | premisesOutsideHours
  deriving DecidableEq, Repr

/-- With force on things. `aggravated`: a circumstance of art. 235, or special gravity.
    [LO:1995:10 art. 240] «El culpable de robo con fuerza en las cosas será castigado con la pena de prisión de uno a tres años. 2. Se impondrá la pena de prisión de dos a cinco años cuando concurra alguna de las circunstancias previstas en el artículo 235.»
    [LO:1995:10 art. 241] «El robo cometido en casa habitada, edificio o local abiertos al público, o en cualquiera de sus dependencias, se castigará con una pena de prisión de dos a cinco años. Si los hechos se hubieran cometido en un establecimiento abierto al público, o en cualquiera de sus dependencias, fuera de las horas de apertura, se impondrá una pena de
    prisión de uno a cinco años.» «Se impondrá una pena de dos a seis años de prisión cuando los hechos a que se refieren los apartados anteriores revistan especial gravedad» «y, en todo caso, cuando concurra alguna de las circunstancias expresadas en el artículo 235» -/
def burglary (pl : RobberyPlace) (aggravated : Bool) : Penalties :=
  match pl, aggravated with
  | .elsewhere, false => [p 12 36] | .elsewhere, true => [p 24 60]
  | .dwellingOrOpenPremises, false => [p 24 60] | .premisesOutsideHours, false => [p 12 60]
  | _, true => [p 24 72]

/-- With violence or intimidation. [LO:1995:10 art. 242] «El culpable de robo con violencia o intimidación en las personas será castigado con la pena de prisión de dos a cinco años, sin perjuicio de la que pudiera corresponder a los actos de violencia física que realizase. 2. Cuando el robo se cometa en casa habitada, edificio o local abiertos al público o en cualquiera
    de sus dependencias, se impondrá la pena de prisión de tres años y seis meses a cinco años. 3. Las penas señaladas en los apartados anteriores se impondrán en su mitad superior cuando el delincuente hiciere uso de armas u otros medios igualmente peligrosos»
    Reading adopted: premises open to the public count here also outside their hours, since only art. 241 makes that distinction. -/
def violentRobbery (pl : RobberyPlace) (weapon : Bool) : Penalties :=
  let base := if pl = .elsewhere then [p 24 60] else [p 42 60]
  if weapon then upper base else base

/-- FINDING: breaking into a home to take a telephone is punished with up to six years and time-barred in ten; taking it there by force of arms from the person who lives in it, with up to five, and time-barred in five; only injuries are punished besides. -/
theorem burglary_outlives_violent_robbery :
    limitationYears (burglary .dwellingOrOpenPremises true) .ordinary = some 10 ∧ limitationYears (violentRobbery .dwellingOrOpenPremises true) .ordinary = some 5 := by decide

/-- [LO:1995:10 art. 243] «obligare a otro, con violencia o intimidación, a realizar u omitir un acto o negocio jurídico en perjuicio de su patrimonio o del de un tercero, será castigado con la pena de prisión de uno a cinco años» -/
def extortion : Penalties := [p 12 60]

/-- Occupation of a building that is nobody's home. [LO:1995:10 art. 245] «El que ocupare, sin autorización debida, un inmueble, vivienda o edificio ajenos que no constituyan morada, o se mantuviere en ellos contra la voluntad de su titular, será castigado con la pena de multa de tres a seis meses.» -/
def squatting : Penalties := [f 3 6]

/-! ## Fraud, disloyal administration, misappropriation -/

/-- Grounds of art. 250.1 other than the amount and the earlier convictions. -/
structure FraudGrounds where
  /-- 1: necessities, dwellings, goods of social use. -/
  necessityOrDwelling : Bool
  /-- 2 and 3: abuse of signature or destroyed records; heritage. -/
  signatureRecordOrHeritage : Bool
  /-- 4: special gravity by the harm and the state the victim is left in. -/
  specialGravity : Finding
  /-- 5, second part. -/
  manyVictims : Finding
  /-- 6: abuse of personal relations or of business or professional credit. -/
  abuseOfTrust : Finding
  /-- 7: deceiving the court. -/
  proceduralFraud : Bool
  deriving DecidableEq, Repr

def noGrounds : FraudGrounds := ⟨false, false, .denied, .denied, .denied, false⟩

/-- Grounds 4 to 7, which with the first one raise the penalty again. -/
def FraudGrounds.fourToSeven (g : FraudGrounds) (amount : NatCents) : Bool :=
  g.specialGravity.isEstablished || decide (euros 50000 < amount) || g.manyVictims.isEstablished || g.abuseOfTrust.isEstablished || g.proceduralFraud

/-- [LO:1995:10 art. 250] «El valor de la defraudación supere los 50.000 euros, o afecte a un elevado número de personas.» «Al delinquir el culpable hubiera sido condenado ejecutoriamente, al menos, por tres delitos menos graves o graves comprendidos en este capítulo, siempre que sean de la misma naturaleza. No se tendrán en cuenta los antecedentes cancelados o que
    debieran serlo.» -/
def aggravatedFraud (amount : NatCents) (g : FraudGrounds) (pr : Priors) : Bool :=
  g.fourToSeven amount || g.necessityOrDwelling || g.signatureRecordOrHeritage || decide (3 ≤ pr.greater)

/-- Penalties of aggravated fraud. [LO:1995:10 art. 250] «El delito de estafa será castigado con las penas de prisión de uno a seis años y multa de seis a doce meses» «Si concurrieran las circunstancias incluidas en los numerales 4.º, 5.º, 6.º o 7.º con la del numeral 1.º del apartado anterior, se impondrán las penas de prisión de cuatro a ocho años y multa de doce a
    veinticuatro meses. La misma pena se impondrá cuando el valor de la defraudación supere los 250.000 euros.» -/
def aggravatedFraudPenalties (amount : NatCents) (g : FraudGrounds) : Penalties :=
  if euros 250000 < amount ∨ (g.necessityOrDwelling = true ∧ g.fourToSeven amount = true) then [p 48 96, f 12 24] else [p 12 72, f 6 12]

/-- Fraud by deceit. [LO:1995:10 art. 248] «Cometen estafa los que, con ánimo de lucro, utilizaren engaño bastante para producir error en otro, induciéndolo a realizar un acto de disposición en perjuicio propio o ajeno. Los reos de estafa serán castigados con la pena de prisión de seis meses a tres años.» «Si la cuantía de lo defraudado no excediere de 400 euros, se impondrá
    la pena de multa de uno a tres meses, salvo si concurriere alguna de las circunstancias del artículo 250. No obstante, en el caso de que el culpable hubiera sido condenado ejecutoriamente al menos por tres delitos de la misma naturaleza, comprendidos en este capítulo, y siendo al menos uno de ellos leve, se impondrá la pena prevista en el párrafo segundo del presente
    artículo. No se tendrán en cuenta los antecedentes penales cancelados o que debieran serlo.» -/
def fraud (amount : NatCents) (g : FraudGrounds) (pr : Priors) : Penalties :=
  if aggravatedFraud amount g pr then aggravatedFraudPenalties amount g
  else if smallAmount < amount ∨ (3 ≤ pr.light + pr.greater ∧ 1 ≤ pr.light) then [p 6 36] else [f 1 3]

/-- What a deceit needs. All three are for the court. -/
def isFraud (sufficientDeceit disposition harm : Finding) (gain : Bool) : Prop :=
  sufficientDeceit.isEstablished = true ∧ disposition.isEstablished = true ∧ harm.isEstablished = true ∧ gain = true
instance (a b c : Finding) (d : Bool) : Decidable (isFraud a b c d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Fraud with computers and payment cards.
    [LO:1995:10 art. 249] «También se consideran reos de estafa y serán castigados con la pena de prisión de seis meses a tres años» «utilizando de forma fraudulenta tarjetas de crédito o débito, cheques de viaje o cualquier otro instrumento de pago material o inmaterial distinto del efectivo o los datos obrantes en cualquiera de ellos, realicen operaciones de cualquier clase en
    perjuicio de su titular o de un tercero» -/
def cardFraud (amount : NatCents) (g : FraudGrounds) (pr : Priors) : Penalties :=
  if aggravatedFraud amount g pr then aggravatedFraudPenalties amount g else [p 6 36]

/-- FINDING: ten euros taken by deceit are a light offence with a fine, and the same ten euros paid with another person's card are punished with at least six months of prison: art. 249 has a penalty of its own and no rule for small amounts, and that of art. 248 is an exception to the penalty of art. 248. -/
theorem card_fraud_has_no_small_amount :
    fraud (euros 10) noGrounds ⟨0, 0⟩ = [f 1 3] ∧ cardFraud (euros 10) noGrounds ⟨0, 0⟩ = [p 6 36] := by decide

/-- The two steps of the amount. A dwelling and more than 50,000 euros together reach the penalty of 250,000. -/
theorem fraud_steps :
    fraud (euros 50000) noGrounds ⟨0, 0⟩ = [p 6 36] ∧ fraud (euros 50000 + 1) noGrounds ⟨0, 0⟩ = [p 12 72, f 6 12] ∧ fraud (euros 250000 + 1) noGrounds ⟨0, 0⟩ = [p 48 96, f 12 24]
    ∧ fraud (euros 60000) { noGrounds with necessityOrDwelling := true } ⟨0, 0⟩ = [p 48 96, f 12 24] := by decide

/-- Limitation goes from one year to five and ten with the amount. -/
theorem fraud_limitation :
    limitationYears (fraud (euros 400) noGrounds ⟨0, 0⟩) .ordinary = some 1 ∧ limitationYears (fraud (euros 401) noGrounds ⟨0, 0⟩) .ordinary = some 5
    ∧ limitationYears (fraud (euros 50001) noGrounds ⟨0, 0⟩) .ordinary = some 10 := by decide

/-- Whoever harms the property administered by exceeding the powers, and whoever keeps what was given on deposit, commission, custody or any title that obliges to return it.
    [LO:1995:10 art. 252] «Serán castigados con las penas del artículo 248 o, en su caso, con las del artículo 250, los que teniendo facultades para administrar un patrimonio ajeno, emanadas de la ley, encomendadas por la autoridad o asumidas mediante un negocio jurídico, las infrinjan excediéndose en el ejercicio de las mismas y, de esa manera, causen un perjuicio al patrimonio
    administrado. 2. Si la cuantía del perjuicio patrimonial no excediere de 400 euros, se impondrá una pena de multa de uno a tres meses.»
    [LO:1995:10 art. 253] «Serán castigados con las penas del artículo 248 o, en su caso, del artículo 250, salvo que ya estuvieran castigados con una pena más grave en otro precepto de este Código, los que, en perjuicio de otro, se apropiaren para sí o para un tercero, de dinero, efectos, valores o cualquier otra cosa mueble, que hubieran recibido en depósito, comisión, o custodia» «Si la
    cuantía de lo apropiado no excediere de 400 euros, se impondrá una pena de multa de uno a tres meses.» -/
def misappropriation (amount : NatCents) (g : FraudGrounds) (pr : Priors) : Penalties :=
  if amount ≤ smallAmount then [f 1 3] else fraud amount g pr

/-- FINDING: the reform that punishes repeated small frauds with prison did not touch disloyal administration and misappropriation. A fourth small fraud, or one that abuses personal trust, is punished with prison; the fourth small misappropriation, by definition an abuse of trust, stays a fine. -/
theorem small_misappropriation_always_a_fine (a : NatCents) (h : a ≤ smallAmount) (g : FraudGrounds) (pr : Priors) :
    misappropriation a g pr = [f 1 3] ∧ fraud (euros 100) noGrounds ⟨3, 0⟩ = [p 6 36] := by
  exact ⟨by simp [misappropriation, h], by decide⟩

/-- Selling or letting what is not one's own, hiding a charge, selling twice, or a sham contract that harms another.
    [LO:1995:10 art. 251] «Será castigado con la pena de prisión de uno a cuatro años: 1.º Quien, atribuyéndose falsamente sobre una cosa mueble o inmueble facultad de disposición de la que carece» «la enajenare, gravare o arrendare a otro, en perjuicio de éste o de tercero. 2.º El que dispusiere de una cosa mueble o inmueble ocultando la existencia de cualquier carga sobre la misma, o el que,
    habiéndola enajenado como libre, la gravare o enajenare nuevamente antes de la definitiva transmisión al adquirente, en perjuicio de éste, o de un tercero. 3.º El que otorgare en perjuicio de otro un contrato simulado.» -/
structure Conveyance where
  mayDispose : Bool
  claimsPower : Bool
  hiddenCharge : Bool
  soldAsFreeThenSoldOrCharged : Bool
  sham : Bool
  harmsAnother : Finding
  deriving DecidableEq, Repr

def Conveyance.criminal (c : Conveyance) : Bool :=
  c.harmsAnother.isEstablished && ((!c.mayDispose && c.claimsPower) || c.hiddenCharge || c.soldAsFreeThenSoldOrCharged || c.sham)

/-- A sham contract that harms nobody is not this offence, and a sale of another's thing that says so is none either. -/
theorem open_sale_of_anothers_thing (h : Finding) : (⟨false, false, false, false, false, h⟩ : Conveyance).criminal = false := by cases h <;> rfl

/-- Keeping something that did not come by such a title, a found thing or a mistaken transfer.
    [LO:1995:10 art. 254] «Quien, fuera de los supuestos del artículo anterior, se apropiare de una cosa mueble ajena, será castigado con una pena de multa de tres a seis meses.» «Si la cuantía de lo apropiado no excediere de 400 euros, se impondrá una pena de multa de uno a dos meses.» -/
def keepingFoundThing (amount : NatCents) : Penalties := if amount ≤ smallAmount then [f 1 2] else [f 3 6]

/-- Members of the family answer only in civil law for these offences between them. `closeRelative`: ascendant, descendant, sibling; `inLawTogether`: relative in the first degree by marriage who lives with the victim.
    [LO:1995:10 art. 268] «Están exentos de responsabilidad criminal y sujetos únicamente a la civil los cónyuges que no estuvieren separados legalmente o de hecho o en proceso judicial de separación, divorcio o nulidad de su matrimonio y los ascendientes, descendientes y hermanos por naturaleza o por adopción, así como los afines en primer grado si viviesen juntos, por los delitos patrimoniales que
    se causaren entre sí, siempre que no concurra violencia o intimidación, o abuso de la vulnerabilidad de la víctima, ya sea por razón de edad, o por tratarse de una persona con discapacidad.» -/
def familyExempt (spouse separatedOrInProceedings closeRelative inLawTogether : Bool) (violenceOrIntimidation : Bool) (abuseOfVulnerability : Finding) : Bool :=
  ((spouse && !separatedOrInProceedings) || closeRelative || inLawTogether) && !violenceOrIntimidation && !abuseOfVulnerability.isEstablished

/-- An adult child who empties the account of a parent is exempt, unless age or disability is abused. Neither covers a partner who is not a spouse. -/
theorem family_cases :
    familyExempt false false true false false .denied = true ∧ familyExempt false false true false false .established = false ∧ familyExempt false false false false false .denied = false := by decide

/-! ## Creditors and insolvency -/

/-- [LO:1995:10 art. 257] «Será castigado con las penas de prisión de uno a cuatro años y multa de doce a veinticuatro meses: 1.º El que se alce con sus bienes en perjuicio de sus acreedores. 2.º Quien con el mismo fin realice cualquier acto de disposición patrimonial o generador de obligaciones que dilate, dificulte o impida la eficacia de un embargo o de un procedimiento ejecutivo o de apremio,
    judicial, extrajudicial o administrativo, iniciado o de previsible iniciación.» «No obstante lo anterior, en el caso de que la deuda u obligación que se trate de eludir sea de Derecho público y la acreedora sea una persona jurídico pública» «la pena a imponer será de prisión de uno a seis años y multa de doce a veinticuatro meses» «se impondrán en su mitad superior en los supuestos previstos en los
    numerales 5.º o 6.º del apartado 1 del artículo 250» -/
def hidingAssets (publicCreditor : Bool) (amountOver50000OrTrust : Bool) : Penalties :=
  let base := if publicCreditor then [p 12 72, f 12 24] else [p 12 48, f 12 24]
  if amountOver50000OrTrust then upper base else base

/-- The insolvent debtor. [LO:1995:10 art. 259] «Será castigado con una pena de prisión de uno a cuatro años y multa de ocho a veinticuatro meses quien, encontrándose en una situación de insolvencia actual o inminente, realice alguna de las siguientes conductas: 1.ª Oculte, cause daños o destruya los bienes»
    [LO:1995:10 art. 259-bis] «con una pena de prisión de dos a seis años y multa de ocho a veinticuatro meses» «Cuando se causare a alguno de los acreedores un perjuicio económico superior a 600.000 euros. 3.ª Cuando al menos la mitad del importe de los créditos concursales tenga como titulares a la Hacienda Pública, sea esta estatal, autonómica, local o foral y a la Seguridad Social.» -/
def insolvencyOffence (manyHarmed : Finding) (largestHarm publicClaims allClaims : NatCents) : Penalties :=
  if manyHarmed.isEstablished = true ∨ euros 600000 < largestHarm ∨ (0 < allClaims ∧ allClaims ≤ 2 * publicClaims) then [p 24 72, f 8 24] else [p 12 48, f 8 24]

/-- [LO:1995:10 art. 259] «Este delito solamente será perseguible cuando el deudor haya dejado de cumplir regularmente sus obligaciones exigibles o haya sido declarado su concurso.» -/
def insolvencyProsecutable (stoppedPayingRegularly insolvencyDeclared : Bool) : Bool := stoppedPayingRegularly || insolvencyDeclared

/-- Whoever hides assets and goes on paying the debts as they fall due is not prosecuted for it. -/
theorem paying_debtor_not_prosecuted : insolvencyProsecutable false false = false := rfl

/-- The false or incomplete list of assets in enforcement; correcting it in time stops the prosecution.
    [LO:1995:10 art. 258] «Será castigado con una pena de prisión de tres meses a un año o multa de seis a dieciocho meses quien, en un procedimiento de ejecución judicial o administrativo, presente a la autoridad o funcionario encargados de la ejecución una relación de bienes o patrimonio incompleta o mendaz, y con ello dilate, dificulte o impida la satisfacción del acreedor.» «Los delitos a que se
    refiere este artículo no serán perseguibles si el autor, antes de que la autoridad o funcionario hubieran descubierto el carácter mendaz o incompleto de la declaración presentada, compareciera ante ellos y presentara una declaración de bienes o patrimonio veraz y completa.» -/
def falseAssetList (hindered correctedBeforeDiscovery : Bool) : Penalties := if hindered && !correctedBeforeDiscovery then [p 3 12, f 6 18] else []

/-- Damage. [LO:1995:10 art. 263] «El que causare daños en propiedad ajena no comprendidos en otros títulos de este Código, será castigado con multa de seis a veinticuatro meses, atendidas la condición económica de la víctima y la cuantía del daño. Si la cuantía del daño causado no excediere de 400 euros, se impondrá una pena de multa de uno a tres meses.»
    [LO:1995:10 art. 267] «Los daños causados por imprudencia grave en cuantía superior a 80.000 euros, serán castigados con la pena de multa de tres a nueve meses» -/
def damage (amount : NatCents) (intended graveNegligence : Bool) : Penalties :=
  if intended then (if amount ≤ smallAmount then [f 1 3] else [f 6 24]) else if graveNegligence && decide (euros 80000 < amount) then [f 3 9] else []

/-- Negligent damage up to 80,000 euros is no offence of damage: under these articles only a civil debt. -/
theorem negligent_damage_is_civil (a : NatCents) (h : a ≤ euros 80000) (g : Bool) : damage a false g = [] := by
  have : ¬ euros 80000 < a := Nat.not_lt.mpr h
  simp [damage, this]

/-! ## Business secrets, copyright, companies, markets -/

inductive MarketOffence where
  /-- [LO:1995:10 art. 270] «Será castigado con la pena de prisión de seis meses a cuatro años y multa de doce a veinticuatro meses el que, con ánimo de obtener un beneficio económico directo o indirecto y en perjuicio de tercero, reproduzca, plagie, distribuya» -/
  | copyright
  /-- [LO:1995:10 art. 278] «para descubrir un secreto de empresa se apoderare por cualquier medio de datos, documentos escritos o electrónicos» «será castigado con la pena de prisión de dos a cuatro años y multa de doce a veinticuatro meses» -/
  | takingTradeSecret
  /-- [LO:1995:10 art. 279] «La difusión, revelación o cesión de un secreto de empresa llevada a cabo por quien tuviere legal o contractualmente obligación de guardar reserva, se castigará con la pena de prisión de dos a cuatro años y multa de doce a veinticuatro meses. Si el secreto se utilizara en provecho propio, las penas se impondrán en su mitad inferior.» -/
  | breachOfTradeSecret (forOwnUse : Bool)
  /-- [LO:1995:10 art. 280] «con conocimiento de su origen ilícito, y sin haber tomado parte en su descubrimiento» «será castigado con la pena de prisión de uno a tres años y multa de doce a veinticuatro meses» -/
  | usingStolenSecret
  /-- [LO:1995:10 art. 284] «Se impondrá la pena de prisión de seis meses a seis años» «Empleando violencia, amenaza, engaño o cualquier otro artificio, alterasen los precios que hubieren de resultar de la libre concurrencia de productos» -/
  | priceManipulation
  /-- [LO:1995:10 art. 290] «Los administradores, de hecho o de derecho, de una sociedad constituida o en formación, que falsearen las cuentas anuales u otros documentos que deban reflejar la situación jurídica o económica de la entidad, de forma idónea para causar un perjuicio económico a la misma, a alguno de sus socios, o a un tercero, serán castigados con la pena de prisión de uno a tres años y multa de
      seis a doce meses.» -/
  | falseAccounts
  /-- [LO:1995:10 art. 291] «impusieren acuerdos abusivos, con ánimo de lucro propio o ajeno, en perjuicio de los demás socios, y sin que reporten beneficios a la misma, serán castigados con la pena de prisión de seis meses a tres años o multa del tanto al triplo del beneficio obtenido»
      [LO:1995:10 art. 292] «La misma pena del artículo anterior se impondrá a los que impusieren o se aprovecharen para sí o para un tercero, en perjuicio de la sociedad o de alguno de sus socios, de un acuerdo lesivo adoptado por una mayoría ficticia» «y sin perjuicio de castigar el hecho como corresponde si constituyese otro delito» -/
  | abusiveResolution
  /-- [LO:1995:10 art. 294] «sometida o que actúe en mercados sujetos a supervisión administrativa, negaren o impidieren la actuación de las personas, órganos o entidades inspectoras o supervisoras, serán castigados con la pena de prisión de seis meses a tres años o multa de doce a veinticuatro meses» -/
  | obstructionOfSupervision
  deriving DecidableEq, Repr

def MarketOffence.penalties : MarketOffence → Penalties
  | .copyright => [p 6 48, f 12 24] | .takingTradeSecret => [p 24 48, f 12 24]
  | .breachOfTradeSecret own => if own then [(.prison, lowerHalf (.ofMonths 24 48)), (.fine, lowerHalf (.ofMonths 12 24))] else [p 24 48, f 12 24]
  | .usingStolenSecret => [p 12 36, f 12 24] | .priceManipulation => [p 6 72, f 24 60] | .falseAccounts => [p 12 36, f 6 12]
  | .abusiveResolution => [p 6 36, (.proportionalFine, ⟨0, 0⟩)] | .obstructionOfSupervision => [p 6 36, f 12 24]

/-- [LO:1995:10 art. 296] «Los hechos descritos en el presente capítulo, sólo serán perseguibles mediante denuncia de la persona agraviada o de su representante legal.» «No será precisa la denuncia exigida en el apartado anterior cuando la comisión del delito afecte a los intereses generales o a una pluralidad de personas.» -/
def corporateNeedsComplaint (generalInterestOrMany : Finding) : Bool := !generalInterestOrMany.isEstablished

/-- Insider dealing is criminal only beyond one of three marks. [LO:1995:10 art. 285] «un beneficio superior a quinientos mil euros o causara un perjuicio de idéntica cantidad; b) que el valor de los instrumentos financieros empleados fuera superior a dos millones de euros; c) que se causara un grave impacto en la integridad del mercado»
    Reading adopted: harm too must be above the amount. -/
def insiderDealing (gain harm instruments : NatCents) (graveImpact : Finding) : Prop :=
  euros 500000 < gain ∨ euros 500000 < harm ∨ euros 2000000 < instruments ∨ graveImpact.isEstablished = true
instance (a b c : NatCents) (g : Finding) : Decidable (insiderDealing a b c g) := inferInstanceAs (Decidable (_ ∨ _))

/-! ## Receiving and laundering -/

/-- Longest prison for whoever buys or hides the proceeds of a property offence of another. `cap`: longest prison for the hidden offence, zero if it carries none.
    [LO:1995:10 art. 298] «con conocimiento de la comisión de un delito contra el patrimonio o el orden socioeconómico, en el que no haya intervenido ni como autor ni como cómplice, ayude a los responsables a aprovecharse de los efectos del mismo, o reciba, adquiera u oculte tales efectos, será castigado con la pena de prisión de seis meses a dos años» «En ningún caso podrá imponerse pena privativa de libertad que
    exceda de la señalada al delito encubierto. Si éste estuviese castigado con pena de otra naturaleza, la pena privativa de libertad será sustituida por la de multa de 12 a 24 meses, salvo que el delito encubierto tenga asignada pena igual o inferior a ésta; en tal caso, se impondrá al culpable la pena de aquel delito en su mitad inferior.» -/
def receiving (ofOffence : Penalties) (heritageNecessityOrGrave : Bool) : Penalties :=
  let own := if heritageNecessityOrGrave then Range.ofMonths 12 36 else Range.ofMonths 6 24
  match ofOffence.find? (fun q => q.1 = .prison) with
  | some q => [(.prison, ⟨min own.lo q.2.hi, min own.hi q.2.hi⟩)]
  | none => match ofOffence with
    | (.fine, r) :: _ => if r.hi ≤ months 24 then [(.fine, lowerHalf r)] else [f 12 24]
    | _ => [f 12 24]

/-- [LO:1995:10 art. 301] «El que adquiera, posea, utilice, convierta, o transmita bienes, sabiendo que éstos tienen su origen en una actividad delictiva, cometida por él o por cualquiera tercera persona, o realice cualquier otro acto para ocultar o encubrir su origen ilícito» «será castigado con la pena de prisión de seis meses a seis años y multa del tanto al triplo del valor de los bienes» «Si los hechos se realizasen por
    imprudencia grave, la pena será de prisión de seis meses a dos años y multa del tanto al triplo. 4. El culpable será igualmente castigado aunque el delito del que provinieren los bienes, o los actos penados en los apartados anteriores hubiesen sido cometidos, total o parcialmente, en el extranjero.»
    [LO:1995:10 art. 302] «También se impondrá la pena en su mitad superior a quienes, siendo sujetos obligados conforme a la normativa de prevención del blanqueo de capitales y de la financiación del terrorismo, cometan cualquiera de las conductas descritas en el artículo 301 en el ejercicio de su actividad profesional.» `aggravated`: proceeds of drugs, trafficking, corruption or the other listed offences. -/
def laundering (knew graveNegligence aggravatedOrigin obligedProfessional organisation : Bool) : Penalties :=
  let fine : Kind × Range := (.proportionalFine, ⟨0, 0⟩)
  if knew then (if aggravatedOrigin || obligedProfessional || organisation then upper [p 6 72] ++ [fine] else [p 6 72, fine])
  else if graveNegligence then (if obligedProfessional || organisation then upper [p 6 24] ++ [fine] else [p 6 24, fine]) else []

/-- Smallest and largest fine for laundering. -/
def launderingFine (value : NatCents) : NatCents × NatCents := (value, 3 * value)

/-- FINDING: the literal words punish with up to six years whoever possesses or uses what comes from an offence of his own, and set no limit by the first offence, as the rule on receiving does. A thief of 500 euros risks eighteen months for the theft and six years for keeping the money; a buyer of the same goods, eighteen months or six years as one or the other article is applied. -/
theorem laundering_exceeds_the_first_offence :
    let theft := Theft.penalties ⟨euros 500, 0, false, ⟨0, 0⟩⟩
    theft = [p 6 18] ∧ receiving theft false = [p 6 18] ∧ (laundering true false false false false).head? = some (p 6 72) := by decide

/-- Buying what comes from a small theft is punished with the lower half of the fine for the theft. -/
theorem buying_small_stolen_goods : receiving (Theft.penalties ⟨euros 100, 0, false, ⟨0, 0⟩⟩) false = [(.fine, ⟨30, 60⟩)] := by decide

end SpanishLaw.Criminal.EconomicOffences
