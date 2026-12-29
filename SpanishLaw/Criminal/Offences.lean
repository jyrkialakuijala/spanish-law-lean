import SpanishLaw.Criminal.Extinction
import SpanishLaw.Criminal.Liability

/-!
# Common offences against persons, privacy, documents, traffic and public authority

The penalties of the law, and what follows from them: class, limitation, prosecution on complaint. Offences against property, creditors and companies are in
`Criminal/EconomicOffences`; against workers, the environment and public administration in `Criminal/PublicOffences`; against the Treasury in `Tax/TaxOffences`; drugs in `Criminal/Drugs`.

COVERS LO:1995:10 138-140, 142, 147-150, 152, 153, 163, 164, 169, 171, 172, 172-bis, 172-ter, 173, 178, 179, 184, 195, 197, 199, 202, 206, 209, 217, 226-228, 379-381, 383, 384, 385-ter
COVERS LO:1995:10 390, 392, 393, 395-397, 399, 456-458, 468, 550, 556
LEFT OUT LO:1995:10 138, 139, 142, 147, 152, 153, 163, 164, 169, 171, 172, 172-ter, 173, 178, 184, 197, 208, 380, 381, 385-ter, 392, 456, 458, 468, 550: qualified and privileged forms, added disqualifications and other paragraphs beyond the penalty quoted
LEFT OUT LO:1995:10 192: supervised release, parental authority, and the upper half for guardians and teachers
LEFT OUT LO:1995:10 215: slander of officials about their office, prosecuted without complaint
LEFT OUT LO:1995:10 201, 215: only who must complain is taken; forgiveness of the victim is in Criminal/Extinction
LEFT OUT LO:1995:10 140-bis: supervised release and loss of parental authority added
-/

namespace SpanishLaw.Criminal.Offences

open SpanishLaw.Core SpanishLaw.Criminal.Punishment SpanishLaw.Criminal.Extinction

/-! ## The table -/

/-- Offences with the words that fix their main penalty. -/
inductive Offence where
  /-- [LO:1995:10 art. 138] «El que matare a otro será castigado, como reo de homicidio, con la pena de prisión de diez a quince años.» -/
  | homicide
  /-- [LO:1995:10 art. 139] «Será castigado con la pena de prisión de quince a veinticinco años, como reo de asesinato, el que matare a otro concurriendo alguna de las circunstancias siguientes: 1.ª Con alevosía. 2.ª Por precio, recompensa o promesa.» -/
  | murder
  /-- [LO:1995:10 art. 140] «El asesinato será castigado con pena de prisión permanente revisable cuando concurra alguna de las siguientes circunstancias» -/
  | gravestMurder
  /-- [LO:1995:10 art. 142] «El que por imprudencia grave causare la muerte de otro, será castigado, como reo de homicidio imprudente, con la pena de prisión de uno a cuatro años.» -/
  | homicideByGraveNegligence
  /-- [LO:1995:10 art. 142] «El que por imprudencia menos grave causare la muerte de otro, será castigado con la pena de multa de tres meses a dieciocho meses.» -/
  | homicideByLesserNegligence
  /-- [LO:1995:10 art. 147] «con la pena de prisión de tres meses a tres años o multa de seis a doce meses, siempre que la lesión requiera objetivamente para su sanidad, además de una primera asistencia facultativa, tratamiento médico o quirúrgico» -/
  | injury
  /-- [LO:1995:10 art. 147] «una lesión no incluida en el apartado anterior, será castigado con la pena de multa de uno a tres meses» -/
  | lightInjury
  /-- [LO:1995:10 art. 147] «El que golpeare o maltratare de obra a otro sin causarle lesión, será castigado con la pena de multa de uno a dos meses.» -/
  | blowWithoutInjury
  /-- Against a wife, former wife or woman partner, or a vulnerable person living with the offender. [LO:1995:10 art. 153] «o golpeare o maltratare de obra a otro sin causarle lesión, cuando la ofendida sea o haya sido esposa, o mujer que esté o haya estado ligada a él por una análoga relación de afectividad aun sin convivencia, o persona especialmente vulnerable que conviva con el autor, será castigado con la pena de prisión de seis meses a un año o de trabajos en beneficios de la comunidad de treinta y uno a ochenta días y, en todo caso, privación del derecho a la tenencia y porte de armas de un año y un día a tres años» -/
  | minorViolenceAgainstPartner
  /-- Against the other persons of art. 173.2. [LO:1995:10 art. 153] «con la pena de prisión de tres meses a un año o de trabajos en beneficio de la comunidad de treinta y uno a ochenta días y, en todo caso, privación del derecho a la tenencia y porte de armas de un año y un día a tres años» -/
  | minorViolenceInFamily
  /-- [LO:1995:10 art. 148] «podrán ser castigadas con la pena de prisión de dos a cinco años, atendiendo al resultado causado o riesgo producido» -/
  | dangerousInjury
  /-- [LO:1995:10 art. 149] «la pérdida o la inutilidad de un órgano o miembro principal, o de un sentido» «será castigado con la pena de prisión de seis a 12 años» -/
  | lossOfPrincipalOrgan
  /-- [LO:1995:10 art. 150] «la pérdida o la inutilidad de un órgano o miembro no principal, o la deformidad, será castigado con la pena de prisión de tres a seis años» -/
  | lossOfOtherOrgan
  /-- [LO:1995:10 art. 152] «Con la pena de prisión de tres a seis meses o multa de seis a dieciocho meses, si se tratare de las lesiones del apartado 1 del artículo 147.» -/
  | injuryByGraveNegligence
  /-- [LO:1995:10 art. 163] «El particular que encerrare o detuviere a otro, privándole de su libertad, será castigado con la pena de prisión de cuatro a seis años.» -/
  | unlawfulDetention
  /-- [LO:1995:10 art. 164] «El secuestro de una persona exigiendo alguna condición para ponerla en libertad, será castigado con la pena de prisión de seis a diez años.» -/
  | kidnapping
  /-- [LO:1995:10 art. 169] «Con la pena de prisión de uno a cinco años, si se hubiere hecho la amenaza exigiendo una cantidad o imponiendo cualquier otra condición, aunque no sea ilícita, y el culpable hubiere conseguido su propósito.» -/
  | threatOfCrimeConditionMet
  /-- [LO:1995:10 art. 169] «De no conseguirlo, se impondrá la pena de prisión de seis meses a tres años.» -/
  | threatOfCrimeConditionNotMet
  /-- [LO:1995:10 art. 169] «Con la pena de prisión de seis meses a dos años, cuando la amenaza no haya sido condicional.» -/
  | threatOfCrimeUnconditional
  /-- [LO:1995:10 art. 171] «Las amenazas de un mal que no constituya delito serán castigadas con pena de prisión de tres meses a un año o multa de seis a 24 meses, atendidas la gravedad y circunstancia del hecho, cuando la amenaza fuere condicional y la condición no consistiere en una conducta debida.» -/
  | threatOfOtherHarm
  /-- [LO:1995:10 art. 171] «bajo la amenaza de revelar o difundir hechos referentes a su vida privada o relaciones familiares que no sean públicamente conocidos y puedan afectar a su fama, crédito o interés, será castigado con la pena de prisión de dos a cuatro años, si ha conseguido la entrega de todo o parte de lo exigido» -/
  | blackmailPaid
  /-- [LO:1995:10 art. 171] «y con la de cuatro meses a dos años, si no lo consiguiere» -/
  | blackmailUnpaid
  /-- [LO:1995:10 art. 171] «El que de modo leve amenace a quien sea o haya sido su esposa, o mujer que esté o haya estado ligada a él por una análoga relación de afectividad aun sin convivencia, será castigado con la pena de prisión de seis meses a un año o de trabajos en beneficio de la comunidad de treinta y uno a ochenta días y, en todo caso, privación del derecho a la tenencia y porte de armas de un año y un día a tres años» -/
  | lightThreatToPartner
  /-- [LO:1995:10 art. 171] «el que de modo leve amenace a otro será castigado con la pena de multa de uno a tres meses» -/
  | lightThreat
  /-- [LO:1995:10 art. 172] «El que, sin estar legítimamente autorizado, impidiere a otro con violencia hacer lo que la ley no prohíbe, o le compeliere a efectuar lo que no quiere, sea justo o injusto, será castigado con la pena de prisión de seis meses a tres años o con multa de 12 a 24 meses» -/
  | coercion
  /-- [LO:1995:10 art. 172] «el que cause a otro una coacción de carácter leve, será castigado con la pena de multa de uno a tres meses» -/
  | lightCoercion
  /-- [LO:1995:10 art. 172-bis] «El que con intimidación grave o violencia compeliere a otra persona a contraer matrimonio será castigado con una pena de prisión de seis meses a tres años y seis meses o con multa de doce a veinticuatro meses» -/
  | forcedMarriage
  /-- [LO:1995:10 art. 172-ter] «con la pena de prisión de tres meses a dos años o multa de seis a veinticuatro meses el que acose a una persona llevando a cabo de forma insistente y reiterada» -/
  | stalking
  /-- [LO:1995:10 art. 173] «será castigado con la pena de prisión de seis meses a dos años» «en el ámbito de cualquier relación laboral o funcionarial y prevaliéndose de su relación de superioridad, realicen contra otro de forma reiterada actos hostiles o humillantes que, sin llegar a constituir trato degradante, supongan grave
      acoso contra la víctima. Se impondrá también la misma pena al que de forma reiterada lleve a cabo actos hostiles o humillantes que, sin llegar a constituir trato degradante, tengan por objeto impedir el legítimo disfrute de la vivienda» -/
  | degradingTreatmentOrHarassment
  /-- [LO:1995:10 art. 178] «con la pena de prisión de uno a cuatro años, como responsable de agresión sexual, el que realice cualquier acto que atente contra la libertad sexual de otra persona sin su consentimiento» -/
  | sexualAssault
  /-- [LO:1995:10 art. 179] «como reo de violación con la pena de prisión de cuatro a doce años» -/
  | rape
  /-- [LO:1995:10 art. 184] «El que solicitare favores de naturaleza sexual, para sí o para un tercero, en el ámbito de una relación laboral, docente, de prestación de servicios o análoga» «con la pena de prisión de seis a doce meses o multa de diez a quince meses» -/
  | sexualHarassment
  /-- [LO:1995:10 art. 195] «El que no socorriere a una persona que se halle desamparada y en peligro manifiesto y grave, cuando pudiere hacerlo sin riesgo propio ni de terceros, será castigado con la pena de multa de tres a doce meses.» -/
  | omissionOfHelp
  /-- [LO:1995:10 art. 197] «se apodere de sus papeles, cartas, mensajes de correo electrónico o cualesquiera otros documentos o efectos personales, intercepte sus telecomunicaciones o utilice artificios técnicos de escucha» «con las penas de prisión de uno a cuatro años y multa de doce a veinticuatro meses» «Las mismas penas se
      impondrán al que, sin estar autorizado, se apodere, utilice o modifique, en perjuicio de tercero, datos reservados de carácter personal o familiar de otro» -/
  | takingPrivateData
  /-- [LO:1995:10 art. 197] «Se impondrá la pena de prisión de dos a cinco años si se difunden, revelan o ceden a terceros los datos o hechos descubiertos o las imágenes captadas» -/
  | spreadingPrivateData
  /-- [LO:1995:10 art. 199] «El que revelare secretos ajenos, de los que tenga conocimiento por razón de su oficio o sus relaciones laborales, será castigado con la pena de prisión de uno a tres años y multa de seis a doce meses.» -/
  | revealingSecretsOfWork
  /-- [LO:1995:10 art. 199] «El profesional que, con incumplimiento de su obligación de sigilo o reserva, divulgue los secretos de otra persona, será castigado con la pena de prisión de uno a cuatro años, multa de doce a veinticuatro meses e inhabilitación especial para dicha profesión por tiempo de dos a seis años.» -/
  | breachOfProfessionalSecrecy
  /-- [LO:1995:10 art. 202] «El particular que, sin habitar en ella, entrare en morada ajena o se mantuviere en la misma contra la voluntad de su morador, será castigado con la pena de prisión de seis meses a dos años.» -/
  | trespassInHome
  /-- [LO:1995:10 art. 206] «prisión de seis meses a dos años o multa de doce a 24 meses, si se propagaran con publicidad» -/
  | slanderWithPublicity
  /-- [LO:1995:10 art. 209] «Las injurias graves hechas con publicidad se castigarán con la pena de multa de seis a catorce meses» -/
  | insultWithPublicity
  /-- [LO:1995:10 art. 217] «El que contrajere segundo o ulterior matrimonio, a sabiendas de que subsiste legalmente el anterior, será castigado con la pena de prisión de seis meses a un año.» -/
  | bigamy
  /-- [LO:1995:10 art. 226] «con la pena de prisión de tres a seis meses o multa de seis a 12 meses» -/
  | abandonmentOfFamily
  /-- [LO:1995:10 art. 227] «con la pena de prisión de tres meses a un año o multa de seis a 24 meses» -/
  | nonPaymentOfMaintenance
  /-- [LO:1995:10 art. 379] «con la pena de prisión de tres a seis meses o con la de multa de seis a doce meses o con la de trabajos en beneficio de la comunidad de treinta y uno a noventa días, y, en cualquier caso, con la de privación del derecho a conducir vehículos a motor y ciclomotores por tiempo superior a uno y hasta cuatro
      años» -/
  | speedingOrDrinkDriving
  /-- [LO:1995:10 art. 380] «con las penas de prisión de seis meses a dos años y privación del derecho a conducir vehículos a motor y ciclomotores por tiempo superior a uno y hasta seis años» -/
  | recklessDriving
  /-- [LO:1995:10 art. 381] «con las penas de prisión de dos a cinco años, multa de doce a veinticuatro meses y privación del derecho a conducir vehículos a motor y ciclomotores durante un período de seis a diez años» -/
  | contemptForLifeDriving
  /-- [LO:1995:10 art. 383] «con la penas de prisión de seis meses a un año y privación del derecho a conducir vehículos a motor y ciclomotores por tiempo superior a uno y hasta cuatro años» -/
  | refusalOfTest
  /-- [LO:1995:10 art. 384] «con la pena de prisión de tres a seis meses o con la de multa de doce a veinticuatro meses o con la de trabajos en beneficio de la comunidad de treinta y uno a noventa días» -/
  | drivingWithoutLicence
  /-- [LO:1995:10 art. 390] «con las penas de prisión de tres a seis años, multa de seis a veinticuatro meses e inhabilitación especial por tiempo de dos a seis años, la autoridad o funcionario público que, en el ejercicio de sus funciones, cometa falsedad» -/
  | forgeryByOfficial
  /-- [LO:1995:10 art. 392] «El particular que cometiere en documento público, oficial o mercantil, alguna de las falsedades descritas en los tres primeros números del apartado 1 del artículo 390, será castigado con las penas de prisión de seis meses a tres años y multa de seis a doce meses.» -/
  | forgeryOfPublicOrCommercialDocument
  /-- [LO:1995:10 art. 395] «El que, para perjudicar a otro, cometiere en documento privado alguna de las falsedades previstas en los tres primeros números del apartado 1 del artículo 390, será castigado con la pena de prisión de seis meses a dos años.» -/
  | forgeryOfPrivateDocument
  /-- [LO:1995:10 art. 397] «El facultativo que librare certificado falso será castigado con la pena de multa de tres a doce meses.» -/
  | falseMedicalCertificate
  /-- [LO:1995:10 art. 399] «El particular que falsificare una certificación de las designadas en los artículos anteriores será castigado con la pena de multa de tres a seis meses. 2. La misma pena se impondrá al que hiciere uso, a sabiendas, de la certificación» -/
  | forgeryOfCertificate
  /-- [LO:1995:10 art. 456] «Con la pena de prisión de seis meses a dos años y multa de doce a veinticuatro meses, si se imputara un delito grave.» -/
  | falseAccusationOfGraveOffence
  /-- [LO:1995:10 art. 457] «simulare ser responsable o víctima de una infracción penal o denunciare una inexistente, provocando actuaciones procesales, será castigado con la multa de seis a doce meses» -/
  | simulatedOffence
  /-- [LO:1995:10 art. 458] «El testigo que faltare a la verdad en su testimonio en causa judicial, será castigado con las penas de prisión de seis meses a dos años y multa de tres a seis meses.» -/
  | falseTestimony
  /-- [LO:1995:10 art. 468] «con la pena de prisión de seis meses a un año si estuvieran privados de libertad» «Se impondrá en todo caso la pena de prisión de seis meses a un año a los que quebrantaren una pena de las contempladas en el artículo 48» -/
  | breachOfSentenceOrProtection
  /-- [LO:1995:10 art. 550] «prisión de uno a cuatro años y multa de tres a seis meses si el atentado fuera contra autoridad» -/
  | attackOnAuthority
  /-- [LO:1995:10 art. 556] «con la pena de prisión de tres meses a un año o multa de seis a dieciocho meses, los que, sin estar comprendidos en el artículo 550, resistieren o desobedecieren gravemente a la autoridad o sus agentes en el ejercicio de sus funciones» -/
  | graveDisobedience
  /-- [LO:1995:10 art. 556] «Los que faltaren al respeto y consideración debida a la autoridad, en el ejercicio de sus funciones, serán castigados con la pena de multa de uno a tres meses.» -/
  | disrespectOfAuthority
  deriving DecidableEq, Repr

private def p (a b : Nat) : Kind × Range := (.prison, .ofMonths a b)
private def f (a b : Nat) : Kind × Range := (.fine, .ofMonths a b)
private def work (a b : Nat) : Kind × Range := (.communityWork, ⟨a, b⟩)
private def drive (a b : Nat) : Kind × Range := (.driving, ⟨months a + 1, months b⟩)
private def arms : Kind × Range := (.weapons, ⟨years 1 + 1, years 3⟩)
private def dis (a b : Nat) : Kind × Range := (.specialDisqualification, .ofMonths a b)

/-- The penalties quoted above, cumulative or alternative alike, in months for prison and fines. For class and limitation the most serious counts. -/
def Offence.penalties : Offence → List (Kind × Range)
  | .homicide => [p 120 180] | .murder => [p 180 300] | .gravestMurder => [(.reviewablePermanentPrison, ⟨0, 0⟩)]
  | .homicideByGraveNegligence => [p 12 48] | .homicideByLesserNegligence => [f 3 18]
  | .injury => [p 3 36, f 6 12] | .lightInjury => [f 1 3] | .blowWithoutInjury => [f 1 2] | .dangerousInjury => [p 24 60]
  | .minorViolenceAgainstPartner => [p 6 12, work 31 80, arms] | .minorViolenceInFamily => [p 3 12, work 31 80, arms]
  | .lossOfPrincipalOrgan => [p 72 144] | .lossOfOtherOrgan => [p 36 72] | .injuryByGraveNegligence => [p 3 6, f 6 18]
  | .unlawfulDetention => [p 48 72] | .kidnapping => [p 72 120]
  | .threatOfCrimeConditionMet => [p 12 60] | .threatOfCrimeConditionNotMet => [p 6 36] | .threatOfCrimeUnconditional => [p 6 24]
  | .threatOfOtherHarm => [p 3 12, f 6 24] | .blackmailPaid => [p 24 48] | .blackmailUnpaid => [p 4 24] | .lightThreatToPartner => [p 6 12, work 31 80, arms] | .lightThreat => [f 1 3]
  | .coercion => [p 6 36, f 12 24] | .lightCoercion => [f 1 3] | .forcedMarriage => [p 6 42, f 12 24]
  | .stalking => [p 3 24, f 6 24] | .degradingTreatmentOrHarassment => [p 6 24]
  | .sexualAssault => [p 12 48] | .rape => [p 48 144] | .sexualHarassment => [p 6 12, f 10 15, dis 12 15]
  | .omissionOfHelp => [f 3 12]
  | .takingPrivateData => [p 12 48, f 12 24] | .spreadingPrivateData => [p 24 60] | .revealingSecretsOfWork => [p 12 36, f 6 12]
  | .breachOfProfessionalSecrecy => [p 12 48, f 12 24, dis 24 72]
  | .trespassInHome => [p 6 24] | .slanderWithPublicity => [p 6 24, f 12 24] | .insultWithPublicity => [f 6 14]
  | .bigamy => [p 6 12] | .abandonmentOfFamily => [p 3 6, f 6 12] | .nonPaymentOfMaintenance => [p 3 12, f 6 24]
  | .speedingOrDrinkDriving => [p 3 6, f 6 12, work 31 90, drive 12 48] | .recklessDriving => [p 6 24, drive 12 72]
  | .contemptForLifeDriving => [p 24 60, f 12 24, (.driving, .ofYears 6 10)] | .refusalOfTest => [p 6 12, drive 12 48]
  | .drivingWithoutLicence => [p 3 6, f 12 24, work 31 90]
  | .forgeryByOfficial => [p 36 72, f 6 24, dis 24 72] | .forgeryOfPublicOrCommercialDocument => [p 6 36, f 6 12]
  | .forgeryOfPrivateDocument => [p 6 24] | .falseMedicalCertificate => [f 3 12] | .forgeryOfCertificate => [f 3 6]
  | .falseAccusationOfGraveOffence => [p 6 24, f 12 24] | .simulatedOffence => [f 6 12] | .falseTestimony => [p 6 24, f 3 6]
  | .breachOfSentenceOrProtection => [p 6 12]
  | .attackOnAuthority => [p 12 48, f 3 6] | .graveDisobedience => [p 3 12, f 6 18] | .disrespectOfAuthority => [f 1 3]

def Offence.class (o : Offence) : Option Class := offenceClassOf o.penalties

def Offence.special : Offence → Special
  | .slanderWithPublicity | .insultWithPublicity => .insultOrSlander
  | _ => .ordinary

/-- Years to limitation, from the statutory penalty of the completed offence. -/
def Offence.limitation (o : Offence) : Option Nat := limitationYears o.penalties o.special

/-- Every offence of the table has a class and a limitation time. -/
theorem table_complete (o : Offence) : o.class.isSome ∧ o.limitation.isSome := by cases o <;> decide

/-- The light offences of the table: small harms, and four for which the fine starts at three months. -/
theorem light_offences (o : Offence) :
    o.class = some .light ↔ o ∈ [.lightInjury, .blowWithoutInjury, .lightThreat, .lightCoercion, .disrespectOfAuthority,
      .homicideByLesserNegligence, .omissionOfHelp, .falseMedicalCertificate, .forgeryOfCertificate] := by cases o <;> decide

/-- FINDING: a death by negligence that is not grave is a light offence, time-barred in one year, like a slight threat, because its fine starts at three months. A blow by grave negligence that heals with treatment is less grave and
    stays open for five. -/
theorem negligent_death_barred_before_injury :
    Offence.homicideByLesserNegligence.limitation = some 1 ∧ Offence.injuryByGraveNegligence.limitation = some 5 := by decide

/-- Limitation across the table: murder and homicide twenty years, rape and mutilation fifteen, kidnapping and unlawful detention ten, forgery by a private person five. -/
theorem limitation_examples :
    Offence.homicide.limitation = some 20 ∧ Offence.gravestMurder.limitation = some 20 ∧ Offence.rape.limitation = some 15 ∧ Offence.lossOfPrincipalOrgan.limitation = some 15
    ∧ Offence.unlawfulDetention.limitation = some 10 ∧ Offence.forgeryByOfficial.limitation = some 10 ∧ Offence.breachOfProfessionalSecrecy.limitation = some 10
    ∧ Offence.forgeryOfPublicOrCommercialDocument.limitation = some 5 ∧ Offence.slanderWithPublicity.limitation = some 1 := by decide

/-- FINDING: for sexual offences the law does not say which penalty measures the time. Counted by the prison of art. 178 a sexual assault on an adult is time-barred in five years, and sexual harassment too. But art. 192.3 adds to every one of these offences a disqualification from work with minors for two to twenty years more than the
    prison, and the statutory penalty for limitation includes disqualification, as for the professional below: counted with it both reach fifteen years. The table above keeps to the penalty of the article alone.
    [LO:1995:10 art. 192] «una pena de inhabilitación especial para cualquier profesión, oficio o actividades, sean o no retribuidos, que conlleve contacto regular y directo con personas menores de edad, por un tiempo superior entre cinco y veinte años al de la duración de la pena de privación de libertad impuesta en la sentencia si el delito fuera grave, y entre dos y veinte años si fuera menos grave» -/
theorem sexual_assault_five_or_fifteen :
    Offence.sexualAssault.limitation = some 5 ∧ limitationYears (Offence.sexualAssault.penalties ++ [dis (12 + 24) (48 + 240)]) .ordinary = some 15
    ∧ Offence.sexualHarassment.limitation = some 5 ∧ limitationYears (Offence.sexualHarassment.penalties ++ [dis (6 + 24) (12 + 240)]) .ordinary = some 15 := by decide

/-- The accompanying disqualification of the professional, up to six years, doubles the limitation that his prison alone would give. -/
theorem disqualification_lengthens_limitation :
    limitationYears [p 12 48] .ordinary = some 5 ∧ Offence.breachOfProfessionalSecrecy.limitation = some 10 ∧ Offence.breachOfProfessionalSecrecy.class = some .grave := by decide

/-- The same slap or light threat: a fine and one year to limitation between strangers, prison or work, five years and no need of a complaint against a woman who is or was the partner. -/
theorem partner_changes_the_class :
    Offence.blowWithoutInjury.class = some .light ∧ Offence.blowWithoutInjury.limitation = some 1 ∧ Offence.minorViolenceAgainstPartner.class = some .lessGrave
    ∧ Offence.minorViolenceAgainstPartner.limitation = some 5 ∧ Offence.lightThreatToPartner.limitation = some 5 := by decide

/-! ## Who can start the case -/

/-- What the prosecution needs. -/
inductive Start where | publicAction | complaintOfVictim | privateComplaint | complaintOrProsecutor
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 142] «el delito previsto en este apartado solo será perseguible mediante denuncia de la persona agraviada o de su representante legal»
    [LO:1995:10 art. 147] «Los delitos previstos en los dos apartados anteriores sólo serán perseguibles mediante denuncia de la persona agraviada o de su representante legal.»
    [LO:1995:10 art. 171, 172] «Este hecho sólo será perseguible mediante denuncia de la persona agraviada o de su representante legal.»
    [LO:1995:10 art. 172-ter] «Los hechos descritos en este artículo sólo serán perseguibles mediante denuncia de la persona agraviada o de su representante legal.»
    [LO:1995:10 art. 191] «Para proceder por los delitos de agresiones sexuales y acoso sexual será precisa denuncia de la persona agraviada, de su representante legal o querella del Ministerio Fiscal»
    [LO:1995:10 art. 201] «Para proceder por los delitos previstos en este Capítulo será necesaria denuncia de la persona agraviada o de su representante legal.»
    [LO:1995:10 art. 215] «Nadie será penado por calumnia o injuria sino en virtud de querella de la persona ofendida por el delito o de su representante legal.»
    [LO:1995:10 art. 228] «Los delitos previstos en los dos artículos anteriores, sólo se perseguirán previa denuncia de la persona agraviada o de su representante legal.»
    `ofFamily`: the victim is one of the persons of art. 173.2, for whom light threats, light coercion and stalking need no complaint: [LO:1995:10 art. 171, 172] «En estos casos no será exigible la denuncia a que se refiere el párrafo anterior.» `byVehicle`: negligent homicide with a motor vehicle. `protectedVictim`: a minor or a person with a disability in need of special protection:
    [LO:1995:10 art. 201] «No será precisa la denuncia exigida en el apartado anterior» «ni cuando la comisión del delito afecte a los intereses generales, a una pluralidad de personas o si la víctima es una persona menor de edad o una persona con discapacidad necesitada de especial protección»
    [LO:1995:10 art. 228] «Cuando aquélla sea menor de edad, persona con discapacidad necesitada de especial protección o una persona desvalida, también podrá denunciar el Ministerio Fiscal.» -/
def Offence.start (o : Offence) (ofFamily byVehicle protectedVictim : Bool) : Start :=
  match o with
  | .homicideByLesserNegligence => if byVehicle then .publicAction else .complaintOfVictim
  | .lightInjury | .blowWithoutInjury => .complaintOfVictim
  | .lightThreat | .lightCoercion | .stalking => if ofFamily then .publicAction else .complaintOfVictim
  | .sexualAssault | .rape | .sexualHarassment => .complaintOrProsecutor
  | .takingPrivateData | .spreadingPrivateData | .revealingSecretsOfWork | .breachOfProfessionalSecrecy => if protectedVictim then .publicAction else .complaintOfVictim
  | .abandonmentOfFamily | .nonPaymentOfMaintenance => if protectedVictim then .complaintOrProsecutor else .complaintOfVictim
  | .slanderWithPublicity | .insultWithPublicity => .privateComplaint
  | _ => .publicAction

/-- Workplace harassment is a public offence: an agreement of silence with the victim does not stop the prosecutor. -/
theorem harassment_is_public (a b c : Bool) : Offence.degradingTreatmentOrHarassment.start a b c = .publicAction := rfl

/-- Unpaid maintenance of a child does not depend on the complaint of the other parent alone. -/
theorem prosecutor_for_the_child (a b : Bool) : Offence.nonPaymentOfMaintenance.start a b true = .complaintOrProsecutor ∧ Offence.nonPaymentOfMaintenance.start a b false = .complaintOfVictim := ⟨rfl, rfl⟩

/-! ## Threats -/

/-- A threat as it can stand in a letter or a contract. -/
structure Threat where
  harmIsCrime : Bool
  conditional : Bool
  /-- The condition asks for what is owed anyway. -/
  conditionIsDue : Finding
  achieved : Bool
  /-- To publish facts of private life or family relations, against money. -/
  exposure : Bool
  light : Finding
  deriving DecidableEq, Repr

/-- The offence of a threat between persons who are not a couple or family, if it is one. Announcing a harm that is no crime, with a condition that is owed, is none: a creditor may warn of a lawsuit. An unconditional threat of a harm that is no crime is punished only as light. -/
def Threat.offence (t : Threat) : Option Offence :=
  if t.light.isEstablished then some .lightThreat
  else if t.exposure && t.conditional then some (if t.achieved then .blackmailPaid else .blackmailUnpaid)
  else if t.harmIsCrime then
    some (if t.conditional then (if t.achieved then .threatOfCrimeConditionMet else .threatOfCrimeConditionNotMet) else .threatOfCrimeUnconditional)
  else if t.conditional && !t.conditionIsDue.isEstablished then some .threatOfOtherHarm
  else none

theorem warning_of_lawsuit_is_no_threat : (⟨false, true, .established, false, false, .denied⟩ : Threat).offence = none := by decide

/-- A debt that is really owed does not excuse the threat of a crime. -/
theorem due_debt_does_not_excuse_criminal_threat (t : Threat) (h : t.harmIsCrime = true) (l : t.light.isEstablished = false) : t.offence.isSome := by
  simp only [Threat.offence, h, l]; repeat' split
  all_goals simp_all

/-- Whoever threatens to expose a private matter unless a debt is paid commits the offence even if the debt is real and nothing is paid: art. 171.2 speaks of asking for a sum, owed or not. -/
theorem exposure_for_a_real_debt : (⟨false, true, .established, false, true, .denied⟩ : Threat).offence = some .blackmailUnpaid := by decide

/-! ## False documents -/

inductive DocumentKind where | publicOfficialOrCommercial | privateDoc | certificate
  deriving DecidableEq, Repr

/-- The four ways of falsifying. [LO:1995:10 art. 390] «Alterando un documento en alguno de sus elementos o requisitos de carácter esencial. 2.º Simulando un documento en todo o en parte, de manera que induzca a error sobre su autenticidad. 3.º Suponiendo en un acto la intervención de personas que no la han
    tenido, o atribuyendo a las que han intervenido en él declaraciones o manifestaciones diferentes de las que hubieran hecho. 4.º Faltando a la verdad en la narración de los hechos.» -/
inductive Falsity where | alteration | simulation | inventedParticipation | untrueNarration
  deriving DecidableEq, Repr

/-- The offence of making the document; `none` for an official means that arts. 390 to 398 on officials have to be read for a certificate. In a private document the purpose to harm somebody is needed. -/
def forgery (official : Bool) (k : DocumentKind) (w : Falsity) (toHarm : Finding) : Option Offence :=
  if official then (if k = .publicOfficialOrCommercial then some .forgeryByOfficial else none)
  else match k with
    | .publicOfficialOrCommercial => if w = .untrueNarration then none else some .forgeryOfPublicOrCommercialDocument
    | .privateDoc => if w ≠ .untrueNarration ∧ toHarm.isEstablished = true then some .forgeryOfPrivateDocument else none
    | .certificate => some .forgeryOfCertificate

/-- A private person who writes an untrue statement in a genuine document commits no forgery, in a commercial document either; an official does. The untruth can still be a fraud or a false account. -/
theorem private_untruth_is_no_forgery (k : DocumentKind) (h : k ≠ .certificate) (t : Finding) : forgery false k .untrueNarration t = none := by
  cases k <;> simp_all [forgery]

/-- Using a document known to be false, without having made it: one degree less than the forger, and only in court or to harm somebody.
    [LO:1995:10 art. 393] «El que, a sabiendas de su falsedad, presentare en juicio o, para perjudicar a otro, hiciere uso de un documento falso de los comprendidos en los artículos precedentes, será castigado con la pena inferior en grado a la señalada a los falsificadores.»
    [LO:1995:10 art. 396] «presentare en juicio o, para perjudicar a otro, hiciere uso de un documento falso de los comprendidos en el artículo anterior, incurrirá en la pena inferior en grado» -/
def useOfFalse (forger : Range) (knew inCourt toHarm : Bool) : Option Range := if knew && (inCourt || toHarm) then some (lower forger) else none

/-- Presenting a forged private contract in court: from three months to a day under six. -/
theorem forged_contract_in_court : useOfFalse (.ofMonths 6 24) true true false = some ⟨months 3, months 6 - 1⟩ := by decide

/-! ## Maintenance and driving: exact thresholds -/

/-- [LO:1995:10 art. 227] «El que dejare de pagar durante dos meses consecutivos o cuatro meses no consecutivos cualquier tipo de prestación económica en favor de su cónyuge o sus hijos, establecida en convenio judicialmente aprobado o resolución judicial»
    `unpaid`: the months since the decision, in order, `true` where nothing was paid. -/
def maintenanceOffence (approvedByCourt : Bool) (unpaid : List Bool) : Prop :=
  approvedByCourt = true ∧ (4 ≤ unpaid.countP id ∨ ∃ q ∈ unpaid.zip unpaid.tail, q.1 = true ∧ q.2 = true)
instance (a : Bool) (l : List Bool) : Decidable (maintenanceOffence a l) := inferInstanceAs (Decidable (_ ∧ _))

/-- Every second month unpaid is an offence after seven months, two in a row at once; a private agreement that no court has approved is outside, however long it is broken. -/
theorem maintenance_cases :
    maintenanceOffence true [true, true] ∧ ¬ maintenanceOffence true [true, false, true, false, true] ∧ maintenanceOffence true [true, false, true, false, true, false, true]
    ∧ ¬ maintenanceOffence false (List.replicate 12 true) := by decide

/-- Driving above these limits is always an offence. Alcohol in hundredths of a milligram per litre of breath and of a gram per litre of blood; speed in km/h.
    [LO:1995:10 art. 379] «a velocidad superior en sesenta kilómetros por hora en vía urbana o en ochenta kilómetros por hora en vía interurbana a la permitida reglamentariamente» «bajo la influencia de drogas tóxicas, estupefacientes, sustancias psicotrópicas o de bebidas alcohólicas. En todo caso será condenado con
    dichas penas el que condujere con una tasa de alcohol en aire espirado superior a 0,60 miligramos por litro o con una tasa de alcohol en sangre superior a 1,2 gramos por litro» -/
structure Drive where
  urban : Bool
  limit : Nat
  speed : Nat
  breath : Nat
  blood : Nat
  underInfluence : Finding
  deriving DecidableEq, Repr

def Drive.offence (d : Drive) : Prop :=
  d.limit + (if d.urban then 60 else 80) < d.speed ∨ 60 < d.breath ∨ 120 < d.blood ∨ d.underInfluence.isEstablished = true
instance (d : Drive) : Decidable d.offence := inferInstanceAs (Decidable (_ ∨ _))

/-- Exactly at the limit there is no offence by the figures alone; influence can still be proved. -/
theorem exactly_at_the_limit :
    ¬ (⟨true, 50, 110, 60, 120, .denied⟩ : Drive).offence ∧ (⟨true, 50, 111, 0, 0, .denied⟩ : Drive).offence ∧ (⟨true, 50, 40, 20, 0, .established⟩ : Drive).offence := by decide

/-- FINDING: refusing the breath test is punished with six to twelve months of prison and nothing instead, while the drunk driver who blows gets three to six months or a fine or work. Refusal starts where the offence it hides ends. -/
theorem refusal_worse_than_drink :
    Offence.refusalOfTest.penalties.head? = some (p 6 12) ∧ Offence.speedingOrDrinkDriving.penalties.head? = some (p 3 6) := by decide

/-- The court can lower the prison of the traffic offences by one degree; from three months it then always falls below three, and prison must be replaced.
    [LO:1995:10 art. 385-ter] «En los delitos previstos en los artículos 379, 383, 384 y 385, el Juez o Tribunal, razonándolo en sentencia, podrá rebajar en un grado la pena de prisión» -/
theorem lowered_drink_driving_is_never_prison (d : Nat) (h : (lower (.ofMonths 3 6)).contains d) : (replacement d).isSome := by
  simp only [lower, Range.ofMonths, Range.contains, months] at h
  have : d < 30 * 3 := by omega
  simp [replacement, months, this]

end SpanishLaw.Criminal.Offences
