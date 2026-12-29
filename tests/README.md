# The blind tests

450 fictional Spanish agreements, procedures and decisions, half of them legal and half illegal, judged with the rules in this repository.
[The main README](../README.md) has the summary; this page has every score and what each test showed.

**Method.** The writers of the documents did not see the rules, and the matchers did not see the labels. The label of each document rests
on quoted articles, and a second reader tried to prove it wrong before the set was sealed. Every verdict names a theorem that Lean checks.
A *right* verdict agrees with the label, a *wrong* one contradicts it, and *not covered* means that a rule is missing or that the text
does not decide. The *strict count* also drops verdicts for which the matcher had to supply a fact or bridge a gap.

**First round**, with 294 modules of rules:

| Test | right | wrong | not covered |
|---|---|---|---|
| 100 agreements (`tests/agreements`) | 99 | 0 | 1 |
| The same, strict count | 82 | 0 | 18 |
| 100 procedures of financial firms with their clients (`tests/procedures`) | 92 | 0 | 8 |
| The same, strict count | 81 | 0 | 19 |
| 100 documents from every field, with complex faults (`tests/diverse`) | 83 | 0 | 17 |
| The same, strict count | 74 | 0 | 26 |

**Second round**, with new documents, after rules for the gaps of the first were written (330 modules):

| Test | right | wrong | not covered |
|---|---|---|---|
| 50 agreements (`tests/agreements/second`) | 49 | 0 | 1 |
| The same, strict count | 43 | 0 | 7 |
| 50 procedures of financial firms (`tests/procedures/second`) | 46 | 0 | 4 |
| The same, strict count | 38 | 0 | 12 |
| 50 documents on acts **drawn at random** (`tests/diverse/second`) | 5 | 1 | 44 |
| The same, strict count | 3 | 1 | 46 |

- The last test is the only one that measures how much of Spanish law the rules cover. Its writer drew the acts by a random number
  generator from 3 985 of those in force and skipped 27 draws of 77 that no document could turn on, such as amending acts and the
  organisation of ministries. The model decides 6 of the 50. All other sets are on subjects that people meet often, and rule
  writers and document writers think of the same ones, so their high scores say little about the rest of the law.
- Of the illegal documents the model caught 138 of 150 in the first round. In the second it caught 49 of 50 on the common subjects, among them
  all 25 procedures, and 3 of 25 on the random acts. In all but two of these the clause named is that of the label: P069 names the
  clause next to it, for the same fault, and in B031 the label blames the form of the whole deed.
- No legal document was called illegal in five of the six tests.
- **The one wrong verdict (W021)** seems to be right. The document charges a self-employed person the tax on business activities, and its label says
  "legal". The model answers that natural persons are always exempt (art. 82.1.c of the local finance act), which the writer and the second
  reader of the label had both overlooked. The label stays as it was sealed, and the verdict counts as wrong.
- To clear a document is harder than to catch a fault: most verdicts that the strict count drops are "legal" ones, where some clause has no rule or needs a
  fact that the document does not give.
- For the procedures, European Union regulations decide much in practice (staff dealing, allocation of orders, periodic statements,
  crowdfunding). They are not in the sources; documents that turn on them are "not covered".

**How independent the tests are.** Three things weaken them:

- Writers, matchers, second readers and the author of the rules were instances of one language model. An error that they share would not show, and
  knowing the law may have helped a matcher to choose the facts. No jurist has checked the labels.
- In the first round the instance that coordinated the work had seen the procedures before it ordered the second reading of the
  rules on investment, and it gave those readers a list of subjects. The readers saw no document or label, but this score is not fully independent.
- The second sets were sealed while the rules for the gaps were being written. The orders for those rules were given before anything was
  known of the new documents, and the rules were frozen before the match. The coordinator saw the subjects of the new sets in between and gave no
  directions after that, except the names of the modules to read again.

Before sealing, the second readers corrected some documents whose label was arguable: 18 of the 150 of the second round. No label was turned round
there. The 33 modules written after the second round, and what was added to others then, have had a second
reading but no blind test.

    python3 -I scripts/check_agreements.py      # the scores; Lean checks the theorem behind each verdict
