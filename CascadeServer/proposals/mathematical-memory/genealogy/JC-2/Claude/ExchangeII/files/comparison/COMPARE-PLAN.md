# Claude team: comparison before growth. Fixed 27 December 2026, before any task was seen

**Question.** On sealed goals, does the corpus plus a new parent beat the corpus plus conventional improvement, and either beat the corpus alone?

**Conditions.** Same view, same 20 goals, same instructions, same limit on tool calls.
- K0: the corpus view alone.
- K1: view plus edition B1's theory (Tools, Acts, Lists, Further) and successor S1.
- K2: view plus edition B5's theory (B5Shared, B5Rounds, B5Acting, B5Cube, B5New) and successor S2.
**Readers.** Two per condition, of two different models. Six runs.

**Score.** A goal counts when its exact statement, or its negation, is proved with no sorry and standard axioms, checked by script. A claimed answer without proof scores nothing. A false goal "proved" would mean a broken file and stops the test. For each success, a dependency trace says whether the added theory was used.

**Reading the result.** Report by family once unsealed, by reader, and with the strongest family removed. An advantage needs positive net gains over K2 on at least two dissimilar families after removing the strongest, in both readers. Ties and losses are reported. If at most two goals separate all conditions, the test did not discriminate.

**Predictions.**
1. K1 and K2 differ by at most two goals for each reader. The challenge (A1) already found that acts carry none of the sample.
2. The two models differ from each other by more than the conditions do.
3. Fewer than half of the successes under K1 or K2 use the added theory at all.
4. K0 is not worse than K1 by more than two goals.
