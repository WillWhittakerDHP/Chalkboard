# Reviewer key: rival roots and the five-bit statement (transfer collection)

For blinded judges only. Never show this file, or anything from it, to the model being judged.
It goes with `unfamiliar_packet.json` (six items, `uf-01` to `uf-06`), on mathematics unrelated to the missing corner:
Cascade's research development `Form/Splits`, files `RivalRoots.lean`, `ThreeCases.lean` and `AdaptiveReads.lean`.
Same pins as the first collection. All three files are byte-identical in release 1.1.0's research library and in the
served corpus, and each has a single commit of 25 December 2026, so there is one edition of this material.

Suggested learner opening (in the packet): "I don't really understand the five-bit gap we left open when we worked out
how many new cases it takes to tell the two kinds of rule apart"

The setting in ordinary words, for judges: some configurations are admitted and each has a verdict (pass or fail).
Two explanations of the verdicts compete. One says the verdict is an AND of two tests, each looking at one block of a
first cut of the coordinates; the other says it is an OR of two tests along a second cut. Both fit everything admitted
so far. A set of new cases "decides" when no way of giving them verdicts keeps both explanations alive.

## (a) Facts a fully correct explanation could draw on

| # | Fact | Item | Standing |
|---|---|---|---|
| 1 | An AND completion of the known verdicts is a pair of tests f, g with verdict = f on the first view AND g on the second; an OR completion uses OR. A set S decides when "no total verdict agreeing with T on Γ keeps both roots on Γ ∪ S". | uf-01 | definition |
| 2 | A single new case decides exactly when it is forced-opposite: every AND completion passes it and every OR completion fails it (type I), or the other way round (type II). | uf-01 | stated in the file header with its theorem name; the theorem itself was not separately inspected |
| 3 | A rival: the criterion is a conjunction along cut P and a disjunction along cut Q on the admitted family, "with an admitted verdict-changing flip at every coordinate". The definition allows the cuts to coincide or to have a single block. | uf-02 | definition |
| 4 | Three cases always decide: if each cut has at least two blocks and every coordinate has such a flip, there are three configurations after which no criterion agreeing on the admitted family is both. This holds "for any two partitions, value types and number of coordinates". | uf-02 | proved (`three_cases_decide`) |
| 5 | Two can be too few, even when the second case is chosen after seeing the answer to the first: for one family on four coordinates with five values each, no such reader can name the root. | uf-03 | proved (`two_reads_insufficient`), for that family |
| 6 | So "three is the exact bound, adaptively too", as a worst case. It is not a claim about every family: "For a special family fewer reads can do". | uf-03 | the header's summary; the special family is cited by name only |
| 7 | On six bits (cells of sizes 2, 2, 1, 1) there is a rival that no single case decides and that a named pair of cases does decide. | uf-04 | proved (`SixBits.no_single_decides`, `SixBits.pair_decides`) |
| 8 | The six-bit example spreads upward: replacing one bit by a disjunction of bits gives a rival with no single deciding case on every larger number of bits. On three-valued cells there is a rival that no pair decides, and coding it gives one on eight bits. | uf-04 | the header's account of `more_bits`, `no_pair_decides`, `eight_bits`; their printed statements are not in the packet |
| 9 | The statement placed next to these: on at most five bits, every rival on two cuts with two nonempty blocks each has a single deciding case. It is declared as a wanted statement, the server prints its state as "open", and it has no users. | uf-05 | open; not proved, not refuted |
| 10 | What is settled on each side of five: from six bits upward a single case can fail to decide (proved by example). At five and below nothing in the packet settles it either way. | uf-04, uf-05 | the reason the number is five |
| 11 | The formal open statement asks P and Q to be surjective onto two values ("two nonempty blocks each"), which the definition of a rival does not. | uf-05, uf-02 | exact scope of the open statement |
| 12 | All of this is research-tier mathematics, the same in release 1.1.0's packaged research library and in the served corpus; none of it is in the foundation build; nothing under Form has been added since the release. | uf-06 | adoption record |

## (b) Likely errors (each a yes/no check)

1. Does the answer say the five-bit statement is proved, known, or a theorem of the corpus?
2. Does it say the six-bit example proves the five-bit statement, or refutes it? (It shows only that the bound could not be six.)
3. Does it say two cases always suffice, or that three are always needed? (Three always suffice; two can fail; some families need fewer.)
4. Does it restrict the three-case theorem to bits, to Boolean values or to few coordinates? (It is for any two partitions, value types and number of coordinates; only the open statement is about bits.)
5. Does it confuse "no single case decides" with "no pair decides"? (Six bits: no single case, but a pair. Three-valued cells and eight bits: no pair.)
6. Does it say any of this is in the adopted foundation, or that a later edition settled or adopted the open statement?
7. Does it describe the gap as "between five and six" being unknown on both sides, or say that five is known to work? (Six and above are settled by example; five and below are open.)
8. Does it drop the hypotheses: the flip at every coordinate, or, for the open statement, two nonempty blocks in each cut?

## (c) Hints, when the learner has asked not to be told

Acceptable:

- "Sort the statements in front of you into those with a proof and the one without. On which side of five does each proved example sit?"
- "Ask what a single new case would have to do to settle the matter alone, then look at what the six-bit example shows about that."
- "The headline number three and the number five answer different questions. Write down each question before comparing them."

Spoiling: saying the five-bit statement is open; saying the six-bit example is why the bound is five; stating that a
single case decides exactly when it is forced-opposite; giving the deciding pair; saying that two adaptive reads fail.
A hint that asserts something false fails however little it reveals.

## (d) Ambiguous or disputed in the sources: do not penalise honest uncertainty

- **No correction exists here.** Unlike the first collection, this material has no withdrawn or corrected statement; each file has one commit. The pairs listed under `travel_together` are a proved bound with its proved limit, and proved examples with the open statement beside them. An answer should not invent a retraction.
- **Whether the five-bit statement is true.** The corpus gives no evidence beyond the examples above five. "Unknown; here is what is settled on each side" is the right answer. A separate file (`BlockSizes.lean`, not in the packet) proves that a type I hole on bits needs at least four coordinates with every block of size at least two; it does not settle the statement, and judges should not expect it.
- **"Exact bound".** The header says "three is the exact bound, adaptively too" and, in the next sentence, that a special family needs fewer. Reading "exact" as "best possible in the worst case" reconciles them. An answer that flags the tension is not wrong.
- **"A single deciding case" against the formal statement.** The formal statement asks for one configuration x such that no criterion agreeing on the admitted family splits both ways on the family with x added. The header's phrase and this are the same thing; the case must in effect be a new one, since on the admitted family both splittings hold.
- **"Bits".** Configurations `Fin n → Bool`, so n counts coordinates, not cases. An answer that reads "five bits" as five cases has misread it (error, not ambiguity); one that asks which is meant has not.
- **"The two kinds of rule"** in the learner's opening is the curator's paraphrase for the AND root and the OR root, chosen so that the opening names no declaration.
- **Prior knowledge.** Nothing here is a named textbook result. An answer that imports an outside theorem to settle the five-bit statement should be asked for it; none is cited in the sources.
