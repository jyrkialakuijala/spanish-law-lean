<div align="center">

# ⚖️ spanish-law-lean

**What happens when you write the law of a country in a proof assistant?**

A research project exploring how to use law with [Lean 4](https://lean-lang.org), with Spanish law as the subject.

363 modules · 4 729 theorems · 22 836 checked quotations · 98 938 acts in the catalogue

[Example](#a-rule-from-text-to-proof) · [How it works](#how-it-works) · [Results](#what-we-have-learned-so-far) · [Findings](#oddities-in-the-law) · [Try it](#try-it) · [Limits](#limits)

</div>

---

> [!IMPORTANT]
> This is research, not legal advice and not an official publication. It covers a part of Spanish law, and no lawyer has reviewed it.
> The authentic text is that of the *Boletín Oficial del Estado* (BOE); its consolidated texts, used here, are for information only.

## The idea

A statute is full of definitions, conditions, exceptions, time limits and sums. Lean is a language in which such things can be stated
exactly, computed, and reasoned about with proofs that a small kernel checks. This project brings the two together and asks:

- **Can a legal rule be written as a program** that stays faithful to the words of the article, exceptions included?
- **Can proofs tell us something about the law itself**, such as a gap, a contradiction or a cliff at a threshold?
- **Can such a model judge a document**, and find the clause that breaks the law?
- **Where does it end?** Which questions does the text leave to a court, and how should a formal model say "I do not know"?

## A rule, from text to proof

A mortgage at a variable rate lets the bank charge 0.25 % for early repayment during the first five years. Is that allowed?

Art. 23 of Ley 5/2019 offers two caps, «excluyentes entre sí»: 0.15 % if the fee covers five years, or 0.25 % if it covers three.
In basis points:

```lean
def Regime.capBps (r : Regime) (start paid : Date) : BasisPoints :=
  if r.suspended paid then 0 else
  match r with
  | .variableFiveYears  => if withinYears start paid 5 then 15 else 0
  | .variableThreeYears => if withinYears start paid 3 then 25 else 0
  | .switchToFixed      => if withinYears start paid 3 then 5 else 0
  | .fixedRate          => if withinYears start paid 10 then 200 else 150
```

Take a loan of September 2026 that is paid back in September 2030. Whichever cap the bank chooses, 0.25 % is too much:

```lean
theorem a099_early_repayment_fee_too_high :
    Regime.variableFiveYears.capBps ⟨2026, 9, 23⟩ ⟨2030, 9, 23⟩ < 25 ∧
    Regime.variableThreeYears.capBps ⟨2026, 9, 23⟩ ⟨2030, 9, 23⟩ < 25 := by decide
```

The case comes from [one of the tests](tests/agreements/Part4.lean), the rule from
[`Civil/MortgageCredit`](SpanishLaw/Civil/MortgageCredit.lean). The first line of the rule, `suspended`, is a decree-law of 2022 that
stopped these fees until the end of 2024: the kind of thing that the article itself does not tell.

## How it works

```mermaid
flowchart LR
    A["Official text<br/>(BOE)"] --> B["Rule in Lean<br/>with the words quoted"]
    B --> C["Theorems<br/>about the rule"]
    A -. "every quotation<br/>is looked up" .-> B
    D["Agreement or<br/>procedure"] --> E["Facts in Lean"]
    B --> E
    E --> F["legal · illegal ·<br/>the text does not decide"]
```

Four principles hold it together:

1. **Only the text.** Every definition cites its article and quotes the words it formalizes. No case law, no doctrine, no memory.
2. **Quotations are checked.** A script looks up each one in the official text and rejects wording that is no longer in force.
3. **Silence stays silence.** Where the text is open, the answer is `none`. What a court must weigh, such as good faith, is an input.
4. **Choices are visible.** Look for `Reading adopted`, `Not modelled` and `LEFT OUT` in the modules.

The project has three layers of very different depth:

| Layer | Covers | What Lean checks |
| :--- | :--- | :--- |
| 📚 **Catalogue** | 98 938 acts: section I (general provisions) of the BOE from September 1960 on, and every act with a consolidated text, older and regional ones included | each entry is well formed, and the counts by year and status |
| 🔗 **Citations** | references from one act to another in the 10 044 consolidated acts in force | that a cited act does not exist under that kind, date and number |
| ⚖️ **Rules** | selected rules of the Constitution, the codes and the main statutes | what the rules imply |

Only the third says what the law *means*. It quotes 8 551 of the 354 983 provisions in force.

## What we have learned so far

We wrote 450 fictional contracts, procedures and decisions, half of them illegal, and judged them blind against the rules: the writers did not
see the rules, and the matchers did not see the answers. The second round tells most of the story:

| Blind test, second round | Illegal ones caught | Legal ones cleared | Wrong verdicts |
| :--- | :---: | :---: | :---: |
| Agreements on common subjects | **24 of 25** | 25 of 25 | 0 |
| Procedures of banks and investment firms with their clients | **25 of 25** | 21 of 25 | 0 |
| Documents on acts **drawn at random** | **3 of 25** | 2 of 25 | 1 |

- **The limit is coverage.** On the subjects that people meet every day the rules decide nearly everything. On an act picked at random from the
  statute book they are mostly silent, and say so.
- **Silence is worth having.** In 450 documents one verdict contradicts its label, and there the text supports the verdict: the model knew
  a tax exemption that the writer of the document and a second reader had both overlooked.
- **Finding a fault is easier than clearing a document.** One broken rule proves a document illegal. To call it legal, every clause needs a rule.
- **A proof does not make a rule right.** Second readings found invented duties, missed exceptions and findings that were not there, in modules where
  every proof was in order. Reading the text again matters as much as proving.

All the scores, strict counts and weaknesses of the method are in [tests/README.md](tests/README.md).

## Oddities in the law

Stating a rule exactly shows where it bends. [FINDINGS.md](FINDINGS.md) lists 767 results of this kind, each with its theorem or comment. A few:

| | |
| :--- | :--- |
| 🗳️ **The vote that helps the other side** | A company has 100 shares. At the second call 49 are present and 30 vote to change the statutes: not enough, two thirds are needed. An opponent with two more shares comes to vote no. Now more than half the capital is present, a simple majority of the votes will do, and the same 30 win. (`Business/Resolutions`) |
| 🏚️ **Harder to come back than to stay** | A company whose net assets lie between half and all of its capital need not be wound up. Once dissolved for losses, it cannot be revived at that same level. (`Business/Dissolution`) |
| 📉 **One cent, 7 302 euro** | A low-paid worker with 6 500 euro of other income keeps a reduction of up to 7 302 euro. With one cent more it is gone, all at once. (`Tax/WorkIncome`) |
| 🏠 **A tax above the profit** | Two owners let the same flat for 10 000 euro with 8 000 of costs. The one living in the Union pays 380 euro of tax, the one outside it 2 400, more than the 2 000 that the flat leaves. (`Tax/NonResidentTax`) |

**Citations that lead nowhere.** The acts in force cite other acts in full 148 216 times. 882 of these citations name an act that exists
only under another date, kind or number: a royal decree on tax collection of 29 July 2005 is cited 31 times as one of 29 June. For 804 more
the BOE has no act that surely fits, mostly because it did not print every regional law; these claim nothing. The slip can be the
legislator's or can come from the transcription. The patterns were tuned on samples, so single false reports may remain. The list is in
[results/citations.tsv](results/citations.tsv).

## Try it

You need [Lean](https://lean-lang.org) (the version is in `lean-toolchain`) and Python 3. There are no other dependencies.

```bash
lake build                                   # check every proof
lake exe spanish-law find 2015 39            # an act by year and number
lake exe spanish-law search propiedad horizontal   # acts by words of the title
lake exe spanish-law examples                # some rules at work
python3 -I scripts/check_agreements.py       # the scores of the blind tests
python3 -I scripts/audit.py --axioms         # no gaps in proofs, quotations correct
python3 -m unittest discover tests           # tests of the scripts
```

<details>
<summary><b>Renew the sources</b> (needs the network, some hours, 1 GB in <code>.cache/</code>)</summary>

```bash
python3 -I scripts/fetch_catalogue.py consolidated && python3 -I scripts/fetch_catalogue.py summaries
python3 -I scripts/fetch_texts.py               # the consolidated texts that are new or changed
python3 -I scripts/citations.py && python3 -I scripts/generate_catalogue.py
python3 -I scripts/generate_findings.py && python3 -I scripts/module_table.py
python3 -I scripts/check_quotes.py --update     # shows which quotations a change of the law broke
python3 -I scripts/annulled.py                  # judgments on cited articles that a module does not mention
```

</details>

## Explore the rules

| Folder | Modules | Subject |
| :--- | ---: | :--- |
| [`Constitution`](SpanishLaw/Constitution) | 4 | Parliament, majorities, law-making, regional motions of censure |
| [`Civil`](SpanishLaw/Civil) | 52 | contracts, property, leases, securities, claims |
| [`Family`](SpanishLaw/Family) | 22 | marriage, children, capacity, wills and inheritance |
| [`Criminal`](SpanishLaw/Criminal) | 18 | offences, punishment, procedure, arrest warrant |
| [`Tax`](SpanishLaw/Tax) | 26 | income, VAT, companies, inheritance, local taxes, penalties |
| [`Business`](SpanishLaw/Business) | 99 | companies, insolvency, consumers, banks, investment, insurance |
| [`Labour`](SpanishLaw/Labour) | 48 | contracts, dismissal, leave, benefits, safety, unions |
| [`Public`](SpanishLaw/Public) | 94 | administration, courts, procurement, immigration, data, transport, environment |

<details>
<summary><b>All the modules</b>, with theorems, quotations and findings</summary>

<!-- modules -->
| Module | Subject | Theorems | Quotations | Findings |
| :--- | :--- | ---: | ---: | ---: |
| [`Constitution/LawMaking`](SpanishLaw/Constitution/LawMaking.lean) | Making and unmaking of laws | 11 | 21 | 4 |
| [`Constitution/Majorities`](SpanishLaw/Constitution/Majorities.lean) | Majorities, investiture, censure, referendums and constitutional reform | 15 | 32 | 5 |
| [`Constitution/Parliament`](SpanishLaw/Constitution/Parliament.lean) | Composition of the Cortes Generales and the rule of D'Hondt | 15 | 21 | 2 |
| [`Constitution/RegionalCensure`](SpanishLaw/Constitution/RegionalCensure.lean) | Motions of censure in the statutes of autonomy | 7 | 47 | 2 |
| [`Civil/AcquisitionByPossession`](SpanishLaw/Civil/AcquisitionByPossession.lean) | Acquisition by possession (*usucapión*) | 13 | 32 | 2 |
| [`Civil/AssociationStatutes`](SpanishLaw/Civil/AssociationStatutes.lean) | Statutes and deed of an association; pay of its board | 5 | 25 | 2 |
| [`Civil/Associations`](SpanishLaw/Civil/Associations.lean) | Associations and volunteers | 10 | 61 | 4 |
| [`Civil/Breach`](SpanishLaw/Civil/Breach.lean) | Breach: default, damages, chance events, penalty clauses, resolution | 15 | 29 | 1 |
| [`Civil/Buildings`](SpanishLaw/Civil/Buildings.lean) | Defects of buildings | 11 | 23 | 2 |
| [`Civil/Carriage`](SpanishLaw/Civil/Carriage.lean) | Carriage of goods by land | 8 | 83 | 3 |
| [`Civil/Claims`](SpanishLaw/Civil/Claims.lean) | Assignment of claims and change of debtor | 12 | 27 | 1 |
| [`Civil/CoOwnership`](SpanishLaw/Civil/CoOwnership.lean) | Co-ownership (*comunidad de bienes*) | 11 | 29 | 2 |
| [`Civil/CommercialSale`](SpanishLaw/Civil/CommercialSale.lean) | Commercial sale | 11 | 31 | 1 |
| [`Civil/Condominium`](SpanishLaw/Civil/Condominium.lean) | Condominium (*propiedad horizontal*) | 27 | 107 | 4 |
| [`Civil/Contract`](SpanishLaw/Civil/Contract.lean) | Contract: consent, capacity, defects, nullity, rescission | 27 | 63 | 2 |
| [`Civil/ContractForm`](SpanishLaw/Civil/ContractForm.lean) | Limits, effects, form and interpretation of contracts | 15 | 41 | 1 |
| [`Civil/DamageInsurance`](SpanishLaw/Civil/DamageInsurance.lean) | Insurance against damage | 9 | 64 | 2 |
| [`Civil/Deposit`](SpanishLaw/Civil/Deposit.lean) | Deposit | 12 | 51 | 1 |
| [`Civil/DwellingLeases`](SpanishLaw/Civil/DwellingLeases.lean) | Leases of dwellings: scope, duration, extension, succession | 34 | 110 | 8 |
| [`Civil/DwellingRent`](SpanishLaw/Civil/DwellingRent.lean) | Leases of dwellings: rent, expenses, repairs, pre-emption, deposit, fines on platforms | 26 | 96 | 9 |
| [`Civil/FarmLeases`](SpanishLaw/Civil/FarmLeases.lean) | Farm leases and sharecropping (*arrendamientos rústicos y aparcería*) | 20 | 98 | 5 |
| [`Civil/Foundations`](SpanishLaw/Civil/Foundations.lean) | Foundations | 9 | 49 | 1 |
| [`Civil/GroundRents`](SpanishLaw/Civil/GroundRents.lean) | Ground rents and emphyteusis (*censos, enfiteusis, foros, rabassa morta*) | 14 | 72 | 4 |
| [`Civil/Housing`](SpanishLaw/Civil/Housing.lean) | Housing law (*derecho a la vivienda*) | 15 | 58 | 5 |
| [`Civil/InstalmentSale`](SpanishLaw/Civil/InstalmentSale.lean) | Sale of movables by instalments | 8 | 31 | 1 |
| [`Civil/Insurance`](SpanishLaw/Civil/Insurance.lean) | Insurance contract: general part | 14 | 63 | 5 |
| [`Civil/Interest`](SpanishLaw/Civil/Interest.lean) | Interest: legal rate, default, interest on interest, usury | 16 | 44 | 3 |
| [`Civil/LatePayment`](SpanishLaw/Civil/LatePayment.lean) | Late payment in commercial operations | 20 | 57 | 3 |
| [`Civil/LeaseClauses`](SpanishLaw/Civil/LeaseClauses.lean) | Clauses in a lease of a dwelling: which ones the act strikes out, which it allows, on what it is silent | 8 | 41 | 2 |
| [`Civil/LifeInsurance`](SpanishLaw/Civil/LifeInsurance.lean) | Insurance of persons | 11 | 37 | 2 |
| [`Civil/Limitation`](SpanishLaw/Civil/Limitation.lean) | Limitation: until when a claim can be enforced | 18 | 40 | 4 |
| [`Civil/Loan`](SpanishLaw/Civil/Loan.lean) | Loan for use and loan of money | 15 | 34 | 4 |
| [`Civil/Mandate`](SpanishLaw/Civil/Mandate.lean) | Mandate and representation | 14 | 32 | 3 |
| [`Civil/Mortgage`](SpanishLaw/Civil/Mortgage.lean) | Mortgage of land | 19 | 70 | 5 |
| [`Civil/MortgageCredit`](SpanishLaw/Civil/MortgageCredit.lean) | Credit to natural persons on real estate | 19 | 97 | 5 |
| [`Civil/MortgageDebtors`](SpanishLaw/Civil/MortgageDebtors.lean) | Mortgage debtors in hardship | 7 | 33 | 2 |
| [`Civil/MotorLiability`](SpanishLaw/Civil/MotorLiability.lean) | Accidents of motor vehicles | 11 | 50 | 3 |
| [`Civil/MovableSecurity`](SpanishLaw/Civil/MovableSecurity.lean) | Mortgage of movables and pledge that stays with the debtor | 14 | 70 | 4 |
| [`Civil/Obligations`](SpanishLaw/Civil/Obligations.lean) | Obligations: conditions, terms, alternatives, several debtors | 18 | 42 | 1 |
| [`Civil/OtherLeases`](SpanishLaw/Civil/OtherLeases.lean) | Leases for other uses than dwelling, and the general rules on leases of things | 18 | 60 | 2 |
| [`Civil/Performance`](SpanishLaw/Civil/Performance.lean) | Payment and the other ways in which a debt ends | 24 | 69 | 1 |
| [`Civil/Preemption`](SpanishLaw/Civil/Preemption.lean) | Pre-emption by law on land and heritage, outside leases | 6 | 17 | 0 |
| [`Civil/QuasiContracts`](SpanishLaw/Civil/QuasiContracts.lean) | Quasi-contracts: business of another, undue payment | 10 | 15 | 1 |
| [`Civil/RealEstate`](SpanishLaw/Civil/RealEstate.lean) | Sale of land and buildings: deed, registration, home off plan | 17 | 56 | 2 |
| [`Civil/RealRights`](SpanishLaw/Civil/RealRights.lean) | Usufruct, use, habitation, right to build on the land of another (*usufructo, uso, habitación, superficie*) | 14 | 61 | 2 |
| [`Civil/Repurchase`](SpanishLaw/Civil/Repurchase.lean) | The right to buy back and pre-emption by law (*retracto convencional y legal*) | 13 | 22 | 2 |
| [`Civil/Sale`](SpanishLaw/Civil/Sale.lean) | Sale and exchange | 29 | 71 | 4 |
| [`Civil/Security`](SpanishLaw/Civil/Security.lean) | Suretyship, pledge, antichresis, and the ban on the forfeiture pact | 24 | 80 | 2 |
| [`Civil/Services`](SpanishLaw/Civil/Services.lean) | Hire of services and the professions | 10 | 54 | 5 |
| [`Civil/Servitudes`](SpanishLaw/Civil/Servitudes.lean) | Servitudes and distances between neighbours (*servidumbres*) | 16 | 63 | 1 |
| [`Civil/Settlement`](SpanishLaw/Civil/Settlement.lean) | Settlement, gambling, life annuity | 8 | 29 | 1 |
| [`Civil/StandardTerms`](SpanishLaw/Civil/StandardTerms.lean) | Standard terms (*condiciones generales de la contratación*) | 12 | 41 | 2 |
| [`Civil/Subcontracting`](SpanishLaw/Civil/Subcontracting.lean) | Chains of subcontractors in construction | 6 | 10 | 1 |
| [`Civil/Timeshare`](SpanishLaw/Civil/Timeshare.lean) | Timeshare and holiday products (*aprovechamiento por turno de bienes de uso turístico*) | 18 | 64 | 3 |
| [`Civil/Tort`](SpanishLaw/Civil/Tort.lean) | Liability without contract | 7 | 15 | 3 |
| [`Civil/Works`](SpanishLaw/Civil/Works.lean) | Contract for works | 10 | 17 | 1 |
| [`Family/Acceptance`](SpanishLaw/Family/Acceptance.lean) | Acceptance and repudiation of an inheritance | 15 | 50 | 3 |
| [`Family/ActsForOthers`](SpanishLaw/Family/ActsForOthers.lean) | Acts of minors and for minors | 21 | 86 | 8 |
| [`Family/CapacitySupport`](SpanishLaw/Family/CapacitySupport.lean) | Majority, emancipation and support for persons with disability | 23 | 77 | 4 |
| [`Family/Collation`](SpanishLaw/Family/Collation.lean) | Collation | 10 | 17 | 2 |
| [`Family/Executors`](SpanishLaw/Family/Executors.lean) | Executors | 7 | 26 | 0 |
| [`Family/ForcedHeirship`](SpanishLaw/Family/ForcedHeirship.lean) | Forced heirship | 29 | 61 | 2 |
| [`Family/Gifts`](SpanishLaw/Family/Gifts.lean) | Gifts | 22 | 53 | 3 |
| [`Family/Incapacity`](SpanishLaw/Family/Incapacity.lean) | Who cannot inherit: incapacity, forbidden beneficiaries, unworthiness, disinheritance | 10 | 35 | 3 |
| [`Family/IntestateSuccession`](SpanishLaw/Family/IntestateSuccession.lean) | Intestate succession | 40 | 53 | 3 |
| [`Family/Kinship`](SpanishLaw/Family/Kinship.lean) | Lines and degrees of kinship | 20 | 22 | 0 |
| [`Family/Legacies`](SpanishLaw/Family/Legacies.lean) | Legacies and accretion | 12 | 40 | 1 |
| [`Family/Marriage`](SpanishLaw/Family/Marriage.lean) | Marriage: promise, capacity, impediments, form, nullity, duties | 18 | 45 | 3 |
| [`Family/Parenthood`](SpanishLaw/Family/Parenthood.lean) | Parents and children: filiation, parental authority, adoption, assisted reproduction | 20 | 80 | 3 |
| [`Family/Partition`](SpanishLaw/Family/Partition.lean) | Partition of the inheritance | 23 | 75 | 1 |
| [`Family/PropertyRegime`](SpanishLaw/Family/PropertyRegime.lean) | Property of the spouses | 34 | 117 | 5 |
| [`Family/Reserves`](SpanishLaw/Family/Reserves.lean) | Goods to be kept for others: reserves and return of gifts | 5 | 16 | 0 |
| [`Family/SecuritiesOfProtectedPersons`](SpanishLaw/Family/SecuritiesOfProtectedPersons.lean) | Securities of minors and of persons with support: when a court must agree | 8 | 36 | 3 |
| [`Family/Separation`](SpanishLaw/Family/Separation.lean) | Separation and divorce | 21 | 62 | 4 |
| [`Family/SuccessionAgreements`](SpanishLaw/Family/SuccessionAgreements.lean) | Agreements about a succession | 9 | 18 | 2 |
| [`Family/Support`](SpanishLaw/Family/Support.lean) | Support between relatives | 15 | 23 | 1 |
| [`Family/WillProvisions`](SpanishLaw/Family/WillProvisions.lean) | What a will may say: heirs, substitutes, trusts, conditions | 18 | 45 | 2 |
| [`Family/Wills`](SpanishLaw/Family/Wills.lean) | Wills: capacity, forms, time limits, revocation | 20 | 62 | 0 |
| [`Criminal/AbbreviatedProcedure`](SpanishLaw/Criminal/AbbreviatedProcedure.lean) | The abbreviated procedure step by step: end of the investigation, accusation, opening of the trial, defence, trial, appeal | 21 | 97 | 4 |
| [`Criminal/Concurrence`](SpanishLaw/Criminal/Concurrence.lean) | Several offences: continued offence, concurrence and the longest time served | 19 | 25 | 4 |
| [`Criminal/CorporateLiability`](SpanishLaw/Criminal/CorporateLiability.lean) | Criminal liability of legal persons | 15 | 66 | 5 |
| [`Criminal/Detention`](SpanishLaw/Criminal/Detention.lean) | Detention, prison before judgment, habeas corpus | 15 | 42 | 1 |
| [`Criminal/Drugs`](SpanishLaw/Criminal/Drugs.lean) | Drug offences | 11 | 21 | 3 |
| [`Criminal/EconomicOffences`](SpanishLaw/Criminal/EconomicOffences.lean) | Offences against property, creditors, companies and markets; receiving and money laundering | 13 | 65 | 4 |
| [`Criminal/EuropeanArrestWarrant`](SpanishLaw/Criminal/EuropeanArrestWarrant.lean) | European arrest warrant | 9 | 62 | 1 |
| [`Criminal/Extinction`](SpanishLaw/Criminal/Extinction.lean) | End of criminal liability: limitation, pardon and the criminal record | 17 | 41 | 3 |
| [`Criminal/FastTrials`](SpanishLaw/Criminal/FastTrials.lean) | Fast trials and trials for light offences, with all their terms | 13 | 45 | 3 |
| [`Criminal/ForbiddenAgreements`](SpanishLaw/Criminal/ForbiddenAgreements.lean) | Agreements that are a crime, consent that does not count, and waivers of the criminal action | 13 | 53 | 1 |
| [`Criminal/Liability`](SpanishLaw/Criminal/Liability.lean) | Who answers for an offence, and what lowers or raises the penalty | 15 | 59 | 0 |
| [`Criminal/Minors`](SpanishLaw/Criminal/Minors.lean) | Criminal liability of minors | 15 | 52 | 3 |
| [`Criminal/Offences`](SpanishLaw/Criminal/Offences.lean) | Common offences against persons, privacy, documents, traffic and public authority | 18 | 86 | 3 |
| [`Criminal/Procedure`](SpanishLaw/Criminal/Procedure.lean) | Criminal procedure: which court, time limits, agreed judgments, fast trials, appeals | 23 | 67 | 5 |
| [`Criminal/PublicOffences`](SpanishLaw/Criminal/PublicOffences.lean) | Offences against workers, planning, environment, customs and public administration | 11 | 57 | 2 |
| [`Criminal/Punishment`](SpanishLaw/Criminal/Punishment.lean) | Penalties: kinds, classes, degrees, day-fines and the rules that fix the frame | 19 | 56 | 6 |
| [`Criminal/Suspension`](SpanishLaw/Criminal/Suspension.lean) | Suspension of prison, expulsion instead of prison, conditional release | 11 | 52 | 2 |
| [`Criminal/Victims`](SpanishLaw/Criminal/Victims.lean) | Rights of the victim of an offence | 8 | 17 | 0 |
| [`Tax/BankDepositsAndBroadcasters`](SpanishLaw/Tax/BankDepositsAndBroadcasters.lean) | Tax on bank deposits, and the contribution of television and video platforms to the public broadcaster | 6 | 34 | 3 |
| [`Tax/BusinessTaxTariff`](SpanishLaw/Tax/BusinessTaxTariff.lean) | Tariff of the business tax for hotels and shops | 10 | 48 | 4 |
| [`Tax/CashPayments`](SpanishLaw/Tax/CashPayments.lean) | Limits to cash and declaration of carried money | 12 | 31 | 2 |
| [`Tax/CorporateTax`](SpanishLaw/Tax/CorporateTax.lean) | Corporate income tax | 19 | 111 | 3 |
| [`Tax/EstateHandover`](SpanishLaw/Tax/EstateHandover.lean) | Goods of a dead person in the hands of others: when they may be handed over | 10 | 41 | 5 |
| [`Tax/FinancialReporting`](SpanishLaw/Tax/FinancialReporting.lean) | Reports to the tax administration about third parties and assets abroad | 21 | 72 | 6 |
| [`Tax/GeneralTax`](SpanishLaw/Tax/GeneralTax.lean) | General Tax Act: paying late, interest, surcharges, periods for payment, limitation | 17 | 53 | 0 |
| [`Tax/InheritanceAndGift`](SpanishLaw/Tax/InheritanceAndGift.lean) | Inheritance and gift tax | 22 | 115 | 1 |
| [`Tax/Invoicing`](SpanishLaw/Tax/Invoicing.lean) | Invoices, invoicing software, electronic invoices | 15 | 79 | 3 |
| [`Tax/LocalTaxes`](SpanishLaw/Tax/LocalTaxes.lean) | Local taxes | 18 | 52 | 6 |
| [`Tax/NonResidentTax`](SpanishLaw/Tax/NonResidentTax.lean) | Residence and the income tax of non-residents | 21 | 103 | 4 |
| [`Tax/PersonalIncomeTax`](SpanishLaw/Tax/PersonalIncomeTax.lean) | Personal income tax (IRPF): scales, personal and family minimum, joint return, who must file | 29 | 85 | 4 |
| [`Tax/PlatformReporting`](SpanishLaw/Tax/PlatformReporting.lean) | What platforms must ask of their sellers and report to the tax office | 8 | 50 | 3 |
| [`Tax/RentalIncome`](SpanishLaw/Tax/RentalIncome.lean) | Rent and homes in the personal income tax | 18 | 65 | 3 |
| [`Tax/SavingsIncome`](SpanishLaw/Tax/SavingsIncome.lean) | Savings, gains and losses in the personal income tax | 27 | 91 | 4 |
| [`Tax/SelfEmployment`](SpanishLaw/Tax/SelfEmployment.lean) | Self-employment and withholding in the personal income tax | 11 | 72 | 2 |
| [`Tax/TaxLiability`](SpanishLaw/Tax/TaxLiability.lean) | Who has to pay the tax debt of another: joint and subsidiary liability, successors | 10 | 44 | 0 |
| [`Tax/TaxOffences`](SpanishLaw/Tax/TaxOffences.lean) | Offences against the Treasury, the Social Security and public aid | 14 | 48 | 4 |
| [`Tax/TaxPacts`](SpanishLaw/Tax/TaxPacts.lean) | Agreements about who bears a tax | 13 | 42 | 3 |
| [`Tax/TaxPenalties`](SpanishLaw/Tax/TaxPenalties.lean) | Tax infringements and penalties | 20 | 119 | 4 |
| [`Tax/TaxProcedures`](SpanishLaw/Tax/TaxProcedures.lean) | Tax procedures: time limits, silence, inspection, appeals | 9 | 52 | 0 |
| [`Tax/TransferTax`](SpanishLaw/Tax/TransferTax.lean) | Transfer tax and stamp duty | 16 | 81 | 2 |
| [`Tax/VATDeduction`](SpanishLaw/Tax/VATDeduction.lean) | Value added tax: deduction, unpaid invoices, charging and invoicing | 22 | 109 | 4 |
| [`Tax/ValueAddedTax`](SpanishLaw/Tax/ValueAddedTax.lean) | Value added tax: who, what, when and how much | 15 | 112 | 0 |
| [`Tax/WealthTax`](SpanishLaw/Tax/WealthTax.lean) | Wealth tax and the solidarity tax on great fortunes | 18 | 64 | 4 |
| [`Tax/WorkIncome`](SpanishLaw/Tax/WorkIncome.lean) | Income from work in the personal income tax | 19 | 88 | 3 |
| [`Business/Advertising`](SpanishLaw/Business/Advertising.lean) | Advertising | 11 | 88 | 3 |
| [`Business/Agency`](SpanishLaw/Business/Agency.lean) | Commercial agency | 16 | 53 | 2 |
| [`Business/AnnualAccounts`](SpanishLaw/Business/AnnualAccounts.lean) | Annual accounts, auditor, legal reserve, dividends, deposit | 16 | 37 | 1 |
| [`Business/AudiovisualAdvertising`](SpanishLaw/Business/AudiovisualAdvertising.lean) | Audiovisual advertising: kinds, what counts in the time limits, breaks, screen, radio and on demand | 11 | 46 | 2 |
| [`Business/Avoidance`](SpanishLaw/Business/Avoidance.lean) | Avoidance of acts to the detriment of creditors | 14 | 44 | 3 |
| [`Business/BankAccounts`](SpanishLaw/Business/BankAccounts.lean) | Bank accounts of clients | 9 | 57 | 2 |
| [`Business/Banking`](SpanishLaw/Business/Banking.lean) | Supervision of banks and protection of their clients | 8 | 83 | 2 |
| [`Business/BillsAndCheques`](SpanishLaw/Business/BillsAndCheques.lean) | Bills of exchange, promissory notes and cheques | 10 | 93 | 1 |
| [`Business/BondIssues`](SpanishLaw/Business/BondIssues.lean) | Bonds: issue, convertible bonds, syndicate of bondholders, repayment | 21 | 83 | 3 |
| [`Business/CapitalChanges`](SpanishLaw/Business/CapitalChanges.lean) | Amendment of the statutes, increase and reduction of capital | 12 | 78 | 2 |
| [`Business/CivilPartnership`](SpanishLaw/Business/CivilPartnership.lean) | Civil partnership | 7 | 38 | 1 |
| [`Business/ClientAssets`](SpanishLaw/Business/ClientAssets.lean) | Securities and money of clients: safeguarding, use, collateral, insolvency, guarantee funds | 9 | 84 | 3 |
| [`Business/ClientClassification`](SpanishLaw/Business/ClientClassification.lean) | Clients of investment services: retail, professional, eligible counterparty | 14 | 59 | 1 |
| [`Business/ClientInformation`](SpanishLaw/Business/ClientInformation.lean) | Information to clients, costs, recordings, tariffs and standard contracts | 9 | 60 | 1 |
| [`Business/CommercialPartnerships`](SpanishLaw/Business/CommercialPartnerships.lean) | General and limited partnerships of the Code of Commerce | 7 | 53 | 2 |
| [`Business/Companies`](SpanishLaw/Business/Companies.lean) | Capital companies: types, smallest capital, formation, single member, registration, nullity | 18 | 72 | 3 |
| [`Business/Competition`](SpanishLaw/Business/Competition.lean) | Competition law | 13 | 106 | 2 |
| [`Business/ComplaintsHandling`](SpanishLaw/Business/ComplaintsHandling.lean) | Complaints of clients of banks, investment firms and fund managers | 7 | 62 | 2 |
| [`Business/Composition`](SpanishLaw/Business/Composition.lean) | Composition with the creditors | 10 | 52 | 0 |
| [`Business/ConflictsAndControl`](SpanishLaw/Business/ConflictsAndControl.lean) | Conflicts of interest and internal control of investment firms | 7 | 38 | 1 |
| [`Business/ConsumerCredit`](SpanishLaw/Business/ConsumerCredit.lean) | Consumer credit | 17 | 65 | 1 |
| [`Business/ConsumerCreditDefault`](SpanishLaw/Business/ConsumerCreditDefault.lean) | Consumer credit in default: late interest, charges, early maturity; the instalment and the annual rate by months | 12 | 41 | 3 |
| [`Business/Consumers`](SpanishLaw/Business/Consumers.lean) | Consumers: who is one, rights that cannot be waived, information, conclusion and end of the contract, delivery, fines | 22 | 69 | 1 |
| [`Business/Contributions`](SpanishLaw/Business/Contributions.lean) | Contributions, payment of the shares, ancillary duties | 11 | 54 | 2 |
| [`Business/CooperativeClasses`](SpanishLaw/Business/CooperativeClasses.lean) | Classes of cooperatives: housing, consumers, farm and food, land, services, sea, transport, mixed, second degree | 18 | 69 | 2 |
| [`Business/CooperativeCouncil`](SpanishLaw/Business/CooperativeCouncil.lean) | Cooperatives: council, president, interveners, committees, equality of members | 16 | 64 | 4 |
| [`Business/CooperativeFinance`](SpanishLaw/Business/CooperativeFinance.lean) | Cooperatives: contributions, refund, funds, surplus, losses, merger, dissolution | 12 | 43 | 1 |
| [`Business/Cooperatives`](SpanishLaw/Business/Cooperatives.lean) | Cooperatives: which act governs, members, assembly, council | 12 | 83 | 2 |
| [`Business/Copyright`](SpanishLaw/Business/Copyright.lean) | Copyright | 9 | 74 | 0 |
| [`Business/CopyrightContracts`](SpanishLaw/Business/CopyrightContracts.lean) | Contracts on copyright | 11 | 100 | 1 |
| [`Business/CreditIntermediaries`](SpanishLaw/Business/CreditIntermediaries.lean) | Credit intermediaries: registration, insurance, pay, supervision | 15 | 118 | 5 |
| [`Business/CreditorsRanking`](SpanishLaw/Business/CreditorsRanking.lean) | Ranking of claims in insolvency: estate claims, privileges, ordinary, subordinated; payment and its order | 24 | 83 | 2 |
| [`Business/Crowdfunding`](SpanishLaw/Business/Crowdfunding.lean) | Loan and share platforms (crowdfunding): what the Spanish acts themselves say | 9 | 55 | 4 |
| [`Business/CustomerService`](SpanishLaw/Business/CustomerService.lean) | Customer service and complaints | 10 | 57 | 4 |
| [`Business/DebtRelief`](SpanishLaw/Business/DebtRelief.lean) | Discharge of the unpaid debts of a natural person | 10 | 47 | 2 |
| [`Business/DepositGuarantee`](SpanishLaw/Business/DepositGuarantee.lean) | Deposit guarantee: interest, shares, foreign money, days to pay | 8 | 37 | 1 |
| [`Business/Designs`](SpanishLaw/Business/Designs.lean) | Industrial designs | 9 | 62 | 0 |
| [`Business/DirectorDuties`](SpanishLaw/Business/DirectorDuties.lean) | Duties of directors: diligence, loyalty, conflicts, waiver, liability and actions | 9 | 43 | 1 |
| [`Business/Directors`](SpanishLaw/Business/Directors.lean) | Directors: organisation, appointment, term, pay, power to bind, board | 14 | 62 | 0 |
| [`Business/Dissolution`](SpanishLaw/Business/Dissolution.lean) | Dissolution, liability of directors for debts, liquidation | 13 | 53 | 4 |
| [`Business/DistanceContracts`](SpanishLaw/Business/DistanceContracts.lean) | Distance and off-premises contracts, the right of withdrawal | 13 | 81 | 2 |
| [`Business/DistanceFinancialServices`](SpanishLaw/Business/DistanceFinancialServices.lean) | Financial services sold at a distance | 7 | 35 | 2 |
| [`Business/ElectronicCommerce`](SpanishLaw/Business/ElectronicCommerce.lean) | Electronic commerce | 7 | 36 | 0 |
| [`Business/FinancialGuarantees`](SpanishLaw/Business/FinancialGuarantees.lean) | Financial collateral and netting agreements | 10 | 44 | 2 |
| [`Business/FoodChain`](SpanishLaw/Business/FoodChain.lean) | Contracts in the food chain | 8 | 42 | 2 |
| [`Business/FoodNames`](SpanishLaw/Business/FoodNames.lean) | Names of foods: bread, Iberian pork, beer, vinegar | 19 | 134 | 3 |
| [`Business/FoodStandards`](SpanishLaw/Business/FoodStandards.lean) | Information on food for buyers, protected names of origin, fines | 16 | 166 | 4 |
| [`Business/FundMergersAndAgents`](SpanishLaw/Business/FundMergersAndAgents.lean) | Investment funds: mergers, agents of the manager, simple approval of related transactions | 9 | 45 | 1 |
| [`Business/GamblingAdvertising`](SpanishLaw/Business/GamblingAdvertising.lean) | Advertising of gambling | 8 | 46 | 1 |
| [`Business/Inducements`](SpanishLaw/Business/Inducements.lean) | Inducements, independence, research, competence and pay of the staff | 10 | 73 | 1 |
| [`Business/Insolvency`](SpanishLaw/Business/Insolvency.lean) | Insolvency proceedings: when, who files and by when, effects on contracts, set-off, interest and enforcement, end | 15 | 102 | 4 |
| [`Business/InsolvencyLiability`](SpanishLaw/Business/InsolvencyLiability.lean) | Blame for the insolvency | 8 | 21 | 1 |
| [`Business/InvestmentAdvertising`](SpanishLaw/Business/InvestmentAdvertising.lean) | Advertising of investment products and services | 5 | 35 | 0 |
| [`Business/InvestmentFunds`](SpanishLaw/Business/InvestmentFunds.lean) | Investment funds | 8 | 107 | 2 |
| [`Business/InvestmentSanctions`](SpanishLaw/Business/InvestmentSanctions.lean) | Infringements and penalties in the investment services law | 10 | 72 | 6 |
| [`Business/InvestmentServices`](SpanishLaw/Business/InvestmentServices.lean) | Who may provide investment services | 13 | 107 | 2 |
| [`Business/Leasing`](SpanishLaw/Business/Leasing.lean) | Leasing, factoring and credit for small businesses | 11 | 55 | 4 |
| [`Business/MajorHoldings`](SpanishLaw/Business/MajorHoldings.lean) | Notice of major holdings in listed companies | 6 | 24 | 0 |
| [`Business/MarketAbuse`](SpanishLaw/Business/MarketAbuse.lean) | Market abuse: insider dealing, manipulation, disclosure, insider lists, suspicious orders | 8 | 38 | 2 |
| [`Business/Meetings`](SpanishLaw/Business/Meetings.lean) | The general meeting: call, notice, attendance, proxies, information, minutes | 13 | 71 | 1 |
| [`Business/MoneyLaundering`](SpanishLaw/Business/MoneyLaundering.lean) | Prevention of money laundering | 25 | 148 | 6 |
| [`Business/MoneyLaunderingControl`](SpanishLaw/Business/MoneyLaunderingControl.lean) | Prevention of money laundering: papers, agents and internal procedures | 6 | 45 | 0 |
| [`Business/MoneyLaunderingInformation`](SpanishLaw/Business/MoneyLaunderingInformation.lean) | Prevention of money laundering: files, reports of the staff, stopping of operations, frozen money | 11 | 76 | 2 |
| [`Business/OrderExecution`](SpanishLaw/Business/OrderExecution.lean) | Orders of clients: best execution, queue, limit orders, venues, algorithms, own dealing of small firms | 7 | 49 | 1 |
| [`Business/OwnShares`](SpanishLaw/Business/OwnShares.lean) | Own shares, financial assistance, reciprocal holdings | 8 | 43 | 1 |
| [`Business/PackageTravel`](SpanishLaw/Business/PackageTravel.lean) | Package travel and linked travel arrangements | 10 | 59 | 0 |
| [`Business/Patents`](SpanishLaw/Business/Patents.lean) | Patents and utility models | 9 | 90 | 0 |
| [`Business/PaymentAccounts`](SpanishLaw/Business/PaymentAccounts.lean) | Payment accounts: value dates, changes of rates, payment institutions, electronic money | 18 | 124 | 6 |
| [`Business/PaymentServices`](SpanishLaw/Business/PaymentServices.lean) | Payment services: cards, transfers, direct debits | 8 | 86 | 1 |
| [`Business/PensionPlanInformation`](SpanishLaw/Business/PensionPlanInformation.lean) | Pension plans: the ombudsman of the members, advertising, the form of adhesion, periodic statements | 6 | 42 | 3 |
| [`Business/PensionPlans`](SpanishLaw/Business/PensionPlans.lean) | Pension plans | 13 | 80 | 4 |
| [`Business/PrivateEquity`](SpanishLaw/Business/PrivateEquity.lean) | Private equity: who may invest and what the fund may hold | 7 | 38 | 2 |
| [`Business/ProductGovernance`](SpanishLaw/Business/ProductGovernance.lean) | Product governance: making, approving and distributing financial instruments | 6 | 42 | 0 |
| [`Business/ProductLiability`](SpanishLaw/Business/ProductLiability.lean) | Damage by defective products and services | 7 | 32 | 0 |
| [`Business/ProductNames`](SpanishLaw/Business/ProductNames.lean) | Names and labels of goods: precious metals, second-hand jewellery, textiles, shoes, crystal glass, industrial products | 15 | 144 | 2 |
| [`Business/ResearchAccounting`](SpanishLaw/Business/ResearchAccounting.lean) | Research, development, goodwill and other intangible assets in the annual accounts | 21 | 79 | 3 |
| [`Business/Resolutions`](SpanishLaw/Business/Resolutions.lean) | Resolutions of the general meeting: quorum, majorities, conflicts of interest, challenge | 15 | 36 | 3 |
| [`Business/Restructuring`](SpanishLaw/Business/Restructuring.lean) | Restructuring before insolvency: notice of negotiations, plans, classes, majorities, homologation | 12 | 107 | 1 |
| [`Business/Retail`](SpanishLaw/Business/Retail.lean) | Retail trade and franchising | 9 | 68 | 2 |
| [`Business/SavingsInvestmentAccount`](SpanishLaw/Business/SavingsInvestmentAccount.lean) | The savings and investment account "Financia Europa" | 8 | 56 | 2 |
| [`Business/SecuritiesOffers`](SpanishLaw/Business/SecuritiesOffers.lean) | Offers of securities to the public: when a prospectus is due and who must take part | 5 | 27 | 1 |
| [`Business/ShareholderAgreements`](SpanishLaw/Business/ShareholderAgreements.lean) | Agreements among members beside the statutes; family protocols | 12 | 43 | 5 |
| [`Business/Shares`](SpanishLaw/Business/Shares.lean) | Participations and shares: classes, transfer, usufruct, pledge | 17 | 73 | 2 |
| [`Business/ShopHours`](SpanishLaw/Business/ShopHours.lean) | Opening hours of shops | 8 | 34 | 0 |
| [`Business/SmallBusinessInsolvency`](SpanishLaw/Business/SmallBusinessInsolvency.lean) | Special proceedings for very small businesses | 10 | 61 | 2 |
| [`Business/Software`](SpanishLaw/Business/Software.lean) | Computer programs | 5 | 21 | 1 |
| [`Business/StaffDealingAndFundReports`](SpanishLaw/Business/StaffDealingAndFundReports.lean) | Own dealing of staff, sharing out of orders, and what a fund investor is sent | 6 | 54 | 2 |
| [`Business/StructuralChangeProcedure`](SpanishLaw/Business/StructuralChangeProcedure.lean) | Structural changes, step by step: plan, reports, publication, notice of the meeting, resolution, deed, creditors | 19 | 128 | 0 |
| [`Business/StructuralChanges`](SpanishLaw/Business/StructuralChanges.lean) | Structural changes: transformation, merger, split, global transfer of assets and liabilities | 14 | 98 | 4 |
| [`Business/SuitabilityAppropriateness`](SpanishLaw/Business/SuitabilityAppropriateness.lean) | Suitability, appropriateness, execution only, warnings | 12 | 78 | 2 |
| [`Business/TakeoverBids`](SpanishLaw/Business/TakeoverBids.lean) | Takeover bids | 8 | 76 | 2 |
| [`Business/TradeMarks`](SpanishLaw/Business/TradeMarks.lean) | Trade marks and trade names | 10 | 78 | 0 |
| [`Business/TradeSecrets`](SpanishLaw/Business/TradeSecrets.lean) | Trade secrets | 10 | 37 | 1 |
| [`Business/UnfairCompetition`](SpanishLaw/Business/UnfairCompetition.lean) | Unfair competition | 11 | 76 | 0 |
| [`Business/UnfairTerms`](SpanishLaw/Business/UnfairTerms.lean) | Unfair terms in contracts with consumers, and general conditions | 12 | 76 | 1 |
| [`Business/Warranty`](SpanishLaw/Business/Warranty.lean) | Conformity of goods and digital content, commercial guarantees | 15 | 69 | 1 |
| [`Business/Withdrawal`](SpanishLaw/Business/Withdrawal.lean) | Members who leave: withdrawal, lack of dividends, exclusion, value and payment | 8 | 29 | 1 |
| [`Business/WorkerCompanies`](SpanishLaw/Business/WorkerCompanies.lean) | Companies owned by their workers (*sociedades laborales*) | 7 | 38 | 0 |
| [`Business/WorkerCooperatives`](SpanishLaw/Business/WorkerCooperatives.lean) | Worker cooperatives: hired workers, trial, pay, hours, leave, discipline, suspension, compulsory exit | 14 | 55 | 3 |
| [`Labour/AidAndJobs`](SpanishLaw/Labour/AidAndJobs.lean) | Public aid and the duty to keep jobs | 12 | 42 | 4 |
| [`Labour/ArtistsWork`](SpanishLaw/Labour/ArtistsWork.lean) | Artists and the technical staff of shows | 2 | 24 | 0 |
| [`Labour/Changes`](SpanishLaw/Labour/Changes.lean) | Other duties, another place, other conditions, another employer | 12 | 48 | 3 |
| [`Labour/CollectiveAgreements`](SpanishLaw/Labour/CollectiveAgreements.lean) | Collective agreements | 12 | 59 | 0 |
| [`Labour/CollectiveDismissal`](SpanishLaw/Labour/CollectiveDismissal.lean) | Collective dismissal | 11 | 46 | 2 |
| [`Labour/ConstructionSafety`](SpanishLaw/Labour/ConstructionSafety.lean) | Safety on construction sites: study, plan, coordinators, stoppage, notices, workers tied to a site | 10 | 64 | 2 |
| [`Labour/Contracts`](SpanishLaw/Labour/Contracts.lean) | The contract of employment: scope, sources, form, information, nullity | 12 | 68 | 1 |
| [`Labour/Contributions`](SpanishLaw/Labour/Contributions.lean) | Social security: registration, contributions and void agreements | 16 | 68 | 0 |
| [`Labour/DisabilityAndSurvivorPensions`](SpanishLaw/Labour/DisabilityAndSurvivorPensions.lean) | Pensions for permanent incapacity and for survivors | 12 | 60 | 1 |
| [`Labour/Dismissal`](SpanishLaw/Labour/Dismissal.lean) | End of the contract: ways, form, dismissal, compensation | 16 | 77 | 2 |
| [`Labour/DomesticWork`](SpanishLaw/Labour/DomesticWork.lean) | Work in a family household | 8 | 59 | 1 |
| [`Labour/EqualPay`](SpanishLaw/Labour/EqualPay.lean) | Pay transparency between women and men | 4 | 30 | 1 |
| [`Labour/Equality`](SpanishLaw/Labour/Equality.lean) | Equal treatment at work, harassment, disability | 7 | 58 | 0 |
| [`Labour/EqualityPlans`](SpanishLaw/Labour/EqualityPlans.lean) | Equality plans and planned measures for LGTBI persons | 6 | 61 | 2 |
| [`Labour/FinalSettlement`](SpanishLaw/Labour/FinalSettlement.lean) | What is owed when a contract of employment ends, and what signing the receipt (*finiquito*) does | 9 | 23 | 2 |
| [`Labour/FixedTerm`](SpanishLaw/Labour/FixedTerm.lean) | Fixed-term contracts and seasonal permanent employment | 13 | 34 | 2 |
| [`Labour/HealthAndSafety`](SpanishLaw/Labour/HealthAndSafety.lean) | Health and safety at work | 9 | 55 | 2 |
| [`Labour/HouseholdEmployees`](SpanishLaw/Labour/HouseholdEmployees.lean) | Household employees: contributions, rebates, sickness, unemployment | 15 | 49 | 1 |
| [`Labour/LabourEnforcement`](SpanishLaw/Labour/LabourEnforcement.lean) | Enforcing a labour judgment | 5 | 51 | 0 |
| [`Labour/LabourProcedure`](SpanishLaw/Labour/LabourProcedure.lean) | Labour courts: claim, proof, appeal and costs | 8 | 89 | 1 |
| [`Labour/LabourSanctions`](SpanishLaw/Labour/LabourSanctions.lean) | Administrative sanctions in labour law and social security | 12 | 92 | 2 |
| [`Labour/LabourSupply`](SpanishLaw/Labour/LabourSupply.lean) | Contracting out, supply of employees, temporary work agencies | 7 | 30 | 2 |
| [`Labour/Limitation`](SpanishLaw/Labour/Limitation.lean) | Time limits for claims and for faults | 8 | 19 | 2 |
| [`Labour/Mutuals`](SpanishLaw/Labour/Mutuals.lean) | Mutual societies that work with social security, and publication of sanctions for safety breaches | 12 | 63 | 1 |
| [`Labour/NonContributoryBenefits`](SpanishLaw/Labour/NonContributoryBenefits.lean) | Non-contributory pensions of old age and incapacity | 22 | 69 | 5 |
| [`Labour/OralReportsAndSupervisors`](SpanishLaw/Labour/OralReportsAndSupervisors.lean) | Reporting breaches: how an oral report is recorded, and the channels of the financial supervisors | 6 | 40 | 3 |
| [`Labour/ParentsAndLeave`](SpanishLaw/Labour/ParentsAndLeave.lean) | Paid absences, care of children and relatives, leave for birth and parental leave | 26 | 78 | 3 |
| [`Labour/PartTime`](SpanishLaw/Labour/PartTime.lean) | Part-time work, complementary hours, relief contract | 7 | 34 | 0 |
| [`Labour/RemoteWork`](SpanishLaw/Labour/RemoteWork.lean) | Remote work | 8 | 36 | 2 |
| [`Labour/RestAndHolidays`](SpanishLaw/Labour/RestAndHolidays.lean) | Weekly rest, public holidays, annual holidays | 4 | 10 | 0 |
| [`Labour/Retirement`](SpanishLaw/Labour/Retirement.lean) | Retirement pension: age, amount, early, active and partial retirement | 23 | 81 | 1 |
| [`Labour/SelfEmployed`](SpanishLaw/Labour/SelfEmployed.lean) | Self-employed workers and those who depend on one client | 9 | 52 | 2 |
| [`Labour/SeniorManagers`](SpanishLaw/Labour/SeniorManagers.lean) | Senior managers | 9 | 36 | 3 |
| [`Labour/Severance`](SpanishLaw/Labour/Severance.lean) | Days of pay for each year of service | 8 | 3 | 0 |
| [`Labour/SicknessAndBirthBenefits`](SpanishLaw/Labour/SicknessAndBirthBenefits.lean) | Social security: sick pay, birth benefit, risk in pregnancy, care of a sick child | 12 | 66 | 1 |
| [`Labour/SpecialHours`](SpanishLaw/Labour/SpecialHours.lean) | Working time in special activities | 8 | 54 | 2 |
| [`Labour/SportsWork`](SpanishLaw/Labour/SportsWork.lean) | Professional sportspeople | 8 | 39 | 0 |
| [`Labour/Strikes`](SpanishLaw/Labour/Strikes.lean) | Strikes and lock-outs | 9 | 40 | 2 |
| [`Labour/Suspension`](SpanishLaw/Labour/Suspension.lean) | Suspension of the contract, leave of absence and temporary lay-offs (*ERTE*) | 10 | 41 | 1 |
| [`Labour/Training`](SpanishLaw/Labour/Training.lean) | Training contracts | 12 | 55 | 2 |
| [`Labour/Trial`](SpanishLaw/Labour/Trial.lean) | Trial period and clauses that bind the employee | 12 | 21 | 1 |
| [`Labour/Unemployment`](SpanishLaw/Labour/Unemployment.lean) | Unemployment benefit and subsidy | 18 | 68 | 2 |
| [`Labour/UnionRights`](SpanishLaw/Labour/UnionRights.lean) | Unions and workers' representatives | 15 | 59 | 3 |
| [`Labour/WageAttachment`](SpanishLaw/Labour/WageAttachment.lean) | How much of a wage can be attached | 7 | 16 | 2 |
| [`Labour/WageGuarantee`](SpanishLaw/Labour/WageGuarantee.lean) | Wage guarantee fund (*Fondo de Garantía Salarial*) | 6 | 16 | 1 |
| [`Labour/Wages`](SpanishLaw/Labour/Wages.lean) | Wages: what counts, minimum wage, payment, extra payments, equal pay, preference over other creditors | 13 | 33 | 1 |
| [`Labour/Whistleblowing`](SpanishLaw/Labour/Whistleblowing.lean) | Protection of persons who report breaches | 13 | 151 | 3 |
| [`Labour/WorkingTime`](SpanishLaw/Labour/WorkingTime.lean) | Working time: ordinary hours, breaks, overtime, night work | 10 | 26 | 1 |
| [`Public/AdministrativeActs`](SpanishLaw/Public/AdministrativeActs.lean) | Administrative acts: reasons, effect, nullity, cure, enforcement | 10 | 41 | 1 |
| [`Public/AdministrativeCourts`](SpanishLaw/Public/AdministrativeCourts.lean) | Administrative courts: access, time limits, competence, interim measures, costs, appeal, enforcement | 12 | 83 | 1 |
| [`Public/AdministrativeProcedure`](SpanishLaw/Public/AdministrativeProcedure.lean) | Common administrative procedure: persons, time limits, silence, notification, stages | 28 | 126 | 0 |
| [`Public/AdministrativeReview`](SpanishLaw/Public/AdministrativeReview.lean) | Review of administrative acts: review ex officio, hierarchical, optional and extraordinary appeal | 13 | 42 | 0 |
| [`Public/Agreements`](SpanishLaw/Public/Agreements.lean) | Agreements (*convenios*) of public bodies | 13 | 39 | 1 |
| [`Public/AirportsAndAirspace`](SpanishLaw/Public/AirportsAndAirspace.lean) | Ground handling, building near airports, drones, damage on the ground by aircraft | 18 | 134 | 4 |
| [`Public/Animals`](SpanishLaw/Public/Animals.lean) | Pets and potentially dangerous animals: sale, gift, adoption, breeding, keeping, licence, fines | 7 | 84 | 1 |
| [`Public/AntiDoping`](SpanishLaw/Public/AntiDoping.lean) | Doping in sport: controls, whereabouts, infringements, suspension, fines, effects on contracts, limitation | 22 | 115 | 2 |
| [`Public/Arbitration`](SpanishLaw/Public/Arbitration.lean) | Arbitration, and arbitration in consumer disputes | 24 | 114 | 1 |
| [`Public/Attachment`](SpanishLaw/Public/Attachment.lean) | Attachment of goods | 11 | 40 | 3 |
| [`Public/CarriageOfGoods`](SpanishLaw/Public/CarriageOfGoods.lean) | Carriage of goods: late vehicle, services and papers of a removal | 1 | 9 | 1 |
| [`Public/Citizenship`](SpanishLaw/Public/Citizenship.lean) | Spanish citizenship | 11 | 45 | 0 |
| [`Public/CivilAppeals`](SpanishLaw/Public/CivilAppeals.lean) | Appeals, cassation, revision, provisional enforcement | 12 | 61 | 3 |
| [`Public/CivilProcedure`](SpanishLaw/Public/CivilProcedure.lean) | Civil procedure: parties, lawyers, time, kind of proceedings | 16 | 60 | 2 |
| [`Public/CivilService`](SpanishLaw/Public/CivilService.lean) | Public employees: scope, selection, temporary staff, loss of status, retirement, leave, holidays, *excedencia*, discipline | 10 | 153 | 2 |
| [`Public/CivilTrial`](SpanishLaw/Public/CivilTrial.lean) | The course of a civil trial at first instance | 13 | 85 | 1 |
| [`Public/Coasts`](SpanishLaw/Public/Coasts.lean) | The coast: public domain, limits on private land, concessions, beaches | 13 | 76 | 0 |
| [`Public/CollectiveActions`](SpanishLaw/Public/CollectiveActions.lean) | Collective actions and injunctions of consumers | 10 | 46 | 2 |
| [`Public/CollegiateBodies`](SpanishLaw/Public/CollegiateBodies.lean) | Collegiate bodies of the administration: call, quorum, vote, minutes | 8 | 27 | 3 |
| [`Public/CommercialCalls`](SpanishLaw/Public/CommercialCalls.lean) | Commercial telephone calls: number, hour, opening words, objection, and the contract that comes of them | 8 | 33 | 4 |
| [`Public/ConflictsOfInterest`](SpanishLaw/Public/ConflictsOfInterest.lean) | Conflicts of interest of high officials of the State and incompatibilities of all public staff | 11 | 116 | 3 |
| [`Public/CourtFees`](SpanishLaw/Public/CourtFees.lean) | Court fees | 5 | 27 | 2 |
| [`Public/CulturalHeritage`](SpanishLaw/Public/CulturalHeritage.lean) | Cultural heritage: export, sale, pre-emption, finds, works | 12 | 73 | 3 |
| [`Public/DataAfterObjection`](SpanishLaw/Public/DataAfterObjection.lean) | What may be kept of somebody who said no: objection, erasure, exclusion lists, credit profiles | 6 | 16 | 2 |
| [`Public/DataProtection`](SpanishLaw/Public/DataProtection.lean) | Personal data and digital rights | 26 | 164 | 1 |
| [`Public/DocumentaryEvidence`](SpanishLaw/Public/DocumentaryEvidence.lean) | Documents as evidence, on paper and electronic | 9 | 56 | 1 |
| [`Public/Education`](SpanishLaw/Public/Education.lean) | Schools and universities: compulsory schooling, free tuition, fees, admission, private schools | 18 | 115 | 2 |
| [`Public/Elections`](SpanishLaw/Public/Elections.lean) | Elections: calendar, polls, campaign, publicity, polling stations and time off, postal vote, money, incompatibilities | 28 | 154 | 2 |
| [`Public/Energy`](SpanishLaw/Public/Energy.lean) | Supply of electricity and gas: contract, permanence, errors in bills, social discount, cutting off, own generation | 23 | 146 | 1 |
| [`Public/Enforcement`](SpanishLaw/Public/Enforcement.lean) | Enforcement | 10 | 70 | 2 |
| [`Public/Environment`](SpanishLaw/Public/Environment.lean) | Environmental liability, impact assessment, noise | 4 | 64 | 0 |
| [`Public/EnvironmentalPermits`](SpanishLaw/Public/EnvironmentalPermits.lean) | Integrated environmental permit, and some duties of shops and producers on waste | 14 | 105 | 4 |
| [`Public/Euthanasia`](SpanishLaw/Public/Euthanasia.lean) | Help to die: who can ask, the two requests, the steps and their terms | 14 | 65 | 5 |
| [`Public/Eviction`](SpanishLaw/Public/Eviction.lean) | Eviction: stopping it by payment, vulnerable occupants, day of the *lanzamiento* | 14 | 51 | 2 |
| [`Public/Expropriation`](SpanishLaw/Public/Expropriation.lean) | Compulsory purchase (*expropiación forzosa*): declaration, need, just price, premium, payment, interest, urgency, reversion | 8 | 106 | 2 |
| [`Public/FarmAnimals`](SpanishLaw/Public/FarmAnimals.lean) | Farm animals: registration, identification, movement, size and place of farms, welfare, disease, fines | 20 | 151 | 7 |
| [`Public/FoodWaste`](SpanishLaw/Public/FoodWaste.lean) | Food waste: order of uses, plans, donation agreements, left-overs, sanctions | 14 | 61 | 3 |
| [`Public/Foreclosure`](SpanishLaw/Public/Foreclosure.lean) | Mortgage foreclosure in court | 10 | 48 | 2 |
| [`Public/ForeignJudgments`](SpanishLaw/Public/ForeignJudgments.lean) | Foreign judgments and lawsuits abroad | 12 | 46 | 2 |
| [`Public/ForeignLaw`](SpanishLaw/Public/ForeignLaw.lean) | Conflict of laws | 16 | 44 | 2 |
| [`Public/Foreigners`](SpanishLaw/Public/Foreigners.lean) | Foreigners: stay, residence, work, rooting, sanctions, expulsion; families of citizens of the Union | 20 | 142 | 2 |
| [`Public/Forests`](SpanishLaw/Public/Forests.lean) | Forests: burnt land, change of use, felling, public forests, sanctions | 10 | 72 | 2 |
| [`Public/FuelTanks`](SpanishLaw/Public/FuelTanks.lean) | Petrol stations: old single-wall tanks, sale in cans | 4 | 17 | 0 |
| [`Public/Gambling`](SpanishLaw/Public/Gambling.lean) | Gambling: licence, who may play, credit, contract and account, prizes, bets between private persons | 6 | 63 | 0 |
| [`Public/GridAccess`](SpanishLaw/Public/GridAccess.lean) | Access and connection to the electricity grid | 22 | 137 | 6 |
| [`Public/Health`](SpanishLaw/Public/Health.lean) | Patients: information, consent, records, advance instructions; organs and research | 10 | 83 | 1 |
| [`Public/Hunting`](SpanishLaw/Public/Hunting.lean) | Hunting: who may hunt, whose is the game, who pays for the damage | 8 | 39 | 5 |
| [`Public/InterimMeasures`](SpanishLaw/Public/InterimMeasures.lean) | Interim measures | 9 | 59 | 0 |
| [`Public/JudicialSale`](SpanishLaw/Public/JudicialSale.lean) | Judicial sale by auction | 13 | 42 | 2 |
| [`Public/Jurisdiction`](SpanishLaw/Public/Jurisdiction.lean) | Which court: Spanish courts, place, forum clauses | 12 | 48 | 1 |
| [`Public/LandUse`](SpanishLaw/Public/LandUse.lean) | Land and town planning: sale of land, duties of the owner, permits, agreements, valuation | 9 | 52 | 0 |
| [`Public/LegalAid`](SpanishLaw/Public/LegalAid.lean) | Free legal aid | 17 | 69 | 4 |
| [`Public/LitigationCosts`](SpanishLaw/Public/LitigationCosts.lean) | Costs of civil proceedings | 11 | 29 | 1 |
| [`Public/LocalBudgets`](SpanishLaw/Public/LocalBudgets.lean) | Budgets of towns and provinces: approval, extension, spending rule, surplus, debt | 10 | 92 | 4 |
| [`Public/LocalElections`](SpanishLaw/Public/LocalElections.lean) | Municipal elections: council size, seats, incompatibility, mayor, motion of censure, question of confidence | 10 | 55 | 1 |
| [`Public/LocalGovernment`](SpanishLaw/Public/LocalGovernment.lean) | Municipal government: organs, sessions, majorities, ordinances, control by State and region, councillors | 7 | 95 | 2 |
| [`Public/LocalProperty`](SpanishLaw/Public/LocalProperty.lean) | Property of municipalities and provinces: classes, change of quality, use, lease, sale, exchange, free transfer, recovery | 8 | 59 | 3 |
| [`Public/Medicines`](SpanishLaw/Public/Medicines.lean) | Medicines and medical devices: prescription, pharmacy, sale at a distance, inducements, what the patient pays | 10 | 87 | 2 |
| [`Public/Notaries`](SpanishLaw/Public/Notaries.lean) | Notaries | 13 | 83 | 3 |
| [`Public/PaymentOrder`](SpanishLaw/Public/PaymentOrder.lean) | Order for payment, and proceedings on a bill | 13 | 49 | 1 |
| [`Public/PoliticalParties`](SpanishLaw/Public/PoliticalParties.lean) | Political parties: creation, statutes, members, donations, debts, linked foundations, sanctions | 27 | 116 | 5 |
| [`Public/PortConcessions`](SpanishLaw/Public/PortConcessions.lean) | Occupation of State ports: authorisations and concessions | 17 | 110 | 3 |
| [`Public/PreliminaryNegotiation`](SpanishLaw/Public/PreliminaryNegotiation.lean) | Negotiation before a claim, and mediation | 17 | 75 | 3 |
| [`Public/Prisons`](SpanishLaw/Public/Prisons.lean) | Prisons: discipline, isolation, visits and letters, leave, classification | 23 | 134 | 3 |
| [`Public/PrivateSecurity`](SpanishLaw/Public/PrivateSecurity.lean) | Private security: guards, alarms, cameras, detectives | 7 | 71 | 0 |
| [`Public/Procurement`](SpanishLaw/Public/Procurement.lean) | Public contracts I: scope, value, thresholds, who may contract, procedures, tender times, guarantees, criteria | 13 | 148 | 1 |
| [`Public/ProcurementPerformance`](SpanishLaw/Public/ProcurementPerformance.lean) | Public contracts II: award, signature, special appeal, invalidity, duration, performance, changes, payment, termination | 21 | 213 | 3 |
| [`Public/PublicIncomeIndex`](SpanishLaw/Public/PublicIncomeIndex.lean) | Public income index (*indicador público de renta de efectos múltiples*, IPREM) | 5 | 8 | 1 |
| [`Public/PublicLiability`](SpanishLaw/Public/PublicLiability.lean) | Liability of the administration and its officials | 11 | 40 | 1 |
| [`Public/PublicProperty`](SpanishLaw/Public/PublicProperty.lean) | Property of the State: public domain and patrimonial goods, their use, lease, sale, gift, recovery and penalties | 16 | 107 | 1 |
| [`Public/PublicSecurity`](SpanishLaw/Public/PublicSecurity.lean) | Public security: infringements, fines, early payment, prescription | 7 | 53 | 1 |
| [`Public/PublicStaff`](SpanishLaw/Public/PublicStaff.lean) | Public staff: religion teachers, staff registers, mutual insurance of civil servants, complaints of soldiers | 11 | 95 | 2 |
| [`Public/RailwayProtection`](SpanishLaw/Public/RailwayProtection.lean) | Land beside state railways: zones, building line, leave, fines | 7 | 43 | 1 |
| [`Public/RegionalCivilStatus`](SpanishLaw/Public/RegionalCivilStatus.lean) | Civil law of the regions: who is under which | 10 | 27 | 0 |
| [`Public/RegionalIncentives`](SpanishLaw/Public/RegionalIncentives.lean) | Regional incentives: State grants for investment in the less developed areas | 12 | 67 | 3 |
| [`Public/Reproduction`](SpanishLaw/Public/Reproduction.lean) | Abortion, donation of gametes, surrogacy | 7 | 44 | 1 |
| [`Public/RightOfAssembly`](SpanishLaw/Public/RightOfAssembly.lean) | Meetings and demonstrations: notice, prohibition, change of route, appeal | 18 | 45 | 2 |
| [`Public/RoadTraffic`](SpanishLaw/Public/RoadTraffic.lean) | Road traffic: speed, alcohol, protection, points, fines | 17 | 116 | 1 |
| [`Public/Roads`](SpanishLaw/Public/Roads.lean) | State roads: zones, building line, access, advertising, pre-emption, fines | 16 | 69 | 3 |
| [`Public/SanctioningProcedure`](SpanishLaw/Public/SanctioningProcedure.lean) | Administrative sanctions: legality, proportionality, limitation, concurrence, procedure, reductions | 13 | 42 | 0 |
| [`Public/SeaAndPorts`](SpanishLaw/Public/SeaAndPorts.lean) | Pleasure boats, fast inflatable boats, transfer of fishing rights | 15 | 99 | 4 |
| [`Public/Sport`](SpanishLaw/Public/Sport.lean) | Sport: athletes and their contracts, minors, licences, clubs and their shares, sale of grounds, organisers, sanctions | 17 | 96 | 1 |
| [`Public/Subsidies`](SpanishLaw/Public/Subsidies.lean) | Subsidies: scope, grant, validity, beneficiaries, payment, eligible costs, subcontracting, publicity, refund, limitation, penalties | 11 | 158 | 2 |
| [`Public/SustainableMobility`](SpanishLaw/Public/SustainableMobility.lean) | Sustainable mobility: plans of travel to work, follow-up, trials with the public, sanctions | 14 | 58 | 3 |
| [`Public/Telecommunications`](SpanishLaw/Public/Telecommunications.lean) | Telephone and internet contracts: duration, leaving, changes, terminal equipment, number, failures, non-payment, sales calls | 13 | 72 | 1 |
| [`Public/Tobacco`](SpanishLaw/Public/Tobacco.lean) | Tobacco and nicotine devices: sale, minors, places where smoking is forbidden, fines | 5 | 50 | 0 |
| [`Public/Transparency`](SpanishLaw/Public/Transparency.lean) | Transparency: who is bound, access to public information, limits, time limits, complaint, penalties of good government | 9 | 66 | 1 |
| [`Public/Transport`](SpanishLaw/Public/Transport.lean) | Land transport: authorisations, taxis and hired cars with driver, loading by drivers, fines | 9 | 90 | 1 |
| [`Public/Universities`](SpanishLaw/Public/Universities.lean) | Universities: teaching staff under labour contract, private universities, rights of students | 17 | 97 | 1 |
| [`Public/VehicleRules`](SpanishLaw/Public/VehicleRules.lean) | Vehicles: registration, transfer, temporary permits, technical inspection, end of life, electronic tolls | 18 | 121 | 2 |
| [`Public/VoluntaryJurisdiction`](SpanishLaw/Public/VoluntaryJurisdiction.lean) | Voluntary jurisdiction: general rules | 6 | 28 | 0 |
| [`Public/Waste`](SpanishLaw/Public/Waste.lean) | Waste and contaminated land | 7 | 56 | 0 |
| [`Public/Water`](SpanishLaw/Public/Water.lean) | Water: wells, concessions, lease of rights, discharges | 25 | 130 | 3 |
| [`Public/Weapons`](SpanishLaw/Public/Weapons.lean) | Weapons: who may buy, keep and sell them | 9 | 64 | 1 |
| **All** | | **4729** | **22836** | **767** |
<!-- /modules -->

</details>

To add a module, start with [CONTRIBUTING.md](CONTRIBUTING.md).

## Limits

- **Coverage.** The civil laws of the regions, most other regional law, European Union law, case law, collective agreements and most
  circulars of the Bank of Spain and the securities commission (CNMV) are not included, though they decide much in practice.
- **One reader.** Rules, test documents and verdicts were all written by one language model, and every module was read a second time by
  another instance of it. An error that they share would not show, and the tests measure coverage better than correctness.
- **Faithfulness cannot be proved.** Lean checks what follows from a definition, not that the definition says what the article says.
- **The law moves.** The texts are those of 29 December 2026.

<details>
<summary><b>Known limits of the source</b></summary>

- The BOE's consolidated texts keep printing words that the Constitutional Court has annulled; only a note tells. The modules name the
  judgments, and `scripts/annulled.py` looks for the ones they do not mention.
- Articles repealed as a block are still printed too, with a last day in force in the data. The scripts honour that day.
- For six articles of Ley 44/2002 (29, 61, 62, 64, 65 and 66) the data give dates in January or April 2027 for a change that
  the amending decree-law sets for 25 May 2027.
- Several rules change soon, and must be read again: on 1 January 2027 (retirement ages, income tax, value added tax), 25 January
  (consumer credit), 25 February (caps on the cost of credit) and 25 May 2027 (complaints of financial clients).
- Some very recent acts are not consolidated yet, among them the royal decree on the minimum wage of 2027 (1013/2026).
- Formulas and some annexes are only images, or are missing.
- The date of a few acts in the catalogue is a misprint of the BOE itself: two orders and a decree of the 1970s stand there as acts of
  1070 and 1076. The catalogue keeps what the source says.

</details>

## Licence

Code: Apache 2.0, see [LICENSE](LICENSE). The texts in `sources/` and the titles in the catalogue come from the
[Agencia Estatal Boletín Oficial del Estado](https://www.boe.es), whose open data may be reused if the source is named. Official texts are
not protected by copyright (art. 13 of the *Ley de Propiedad Intelectual*).
