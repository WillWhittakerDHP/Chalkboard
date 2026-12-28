# When can a party be found wrong without naming the right answer?

`Main.lean` compiles with `EXTRA` set to this folder (`Y1Main`, `N1`, `N3` are copies): 36 theorems, no `sorry`, new axiom or `native_decide`. Everything named is proved. "Argued" marks what is not in Lean.

## Verdict

A standard can be derived. A party is wrong, whatever the right answer is, exactly when what it holds cannot all be so. This is blind to names, needs no judge, finds parties wrong, and often fails to decide.

It finds a *party* wrong, never an *answer*. Between two coherent parties who contradict each other, no blind rule decides. The least addition is something directed between them, such as uptake: one party standing on the other's word.

## 1. The least structure

Take the order of standings and a rule saying which sets of sayings are "not wrong". `Standard` asks four things, none mentioning a right answer:

- consequences of what one said do not make one wrong (so taking back never does);
- somebody can be found wrong;
- silence is not wrong;
- whoever is not wrong can answer any question in full and still not be wrong (challenge).

**`standard_iff`.** Such rules are exactly the non-empty sets `K` of admitted situations: one is not wrong iff all one said holds in some member of `K`. An outside truth is `K = {w}`. Coherence is `K` = all situations.

**`blind_unique_iff`.** If every standing has a situation below it, coherence is the only standard blind to names iff the order cannot tell one situation from another. A judge, or a common commitment assumed true, shrinks `K` (argued).

## 2. What symmetry forbids

Let `r i` be the situations in which everything `i` says holds. A rule is *blind* if neither renaming situations nor splitting them by an idle distinction changes a verdict, and *fair* if names of parties do not matter.

- **`blind_iff`.** A blind rule sees only which groups could be exactly the ones who are right.
- **`separable_iff`.** Some blind, fair rule parts `i` from `j` iff no exchange of parties taking `i` to `j` preserves those groups.
- **`two_separable_iff`.** Two parties can be parted iff one says strictly more than the other. Hence **`dispute_tied`**: two coherent parties who contradict each other are both wrong or neither.
- **`two_plans`** (Y1's next problem). Under a rule blind to names of deeds, opposed constant plans are both wrong or neither, so their disagreement yields no outside standard.
- **`opposite`.** The reverse of a blind, fair rule is blind and fair, so symmetry never says *which* side is wrong. Absurdity does.

**Two rules that do condemn coherent parties:**

- *Counting situations.* If only renaming is idle, "contradicted by more than half the situations" is blind, never condemns both, and finds `{0}` wrong against `{1,2}` (`outweighed_finds`). Calling splitting idle excludes it: a real assumption.
- *Counting parties.* With three parties, "two are against you" is blind and fair, yet condemns a party that may be the one who is right (`two_against_unsound`). `sound_iff`: incoherence is the greatest rule never mistaken in any situation.

**Can taking back break the symmetry?** Partly.

- `contest_separates`: a saying its holder's other sayings can bring down differs from one they cannot.
- `contest_is_mutual`: whatever is brought down has a partner that is also brought down. In a minimal conflict every saying is excluded by the rest (`conflict_is_even`).
- `forced_out_iff`: a particular saying must go iff it conflicts with something that cannot be taken back. If everything can be taken back, nothing in particular is forced (`nothing_forced`).

So it parts disputed from undisputed, not faulty from sound.

## 3. The standard at work

**The addition.** `addition_iff`: with extra data `x`, such a dispute can be decided iff `x` changes when the parties are exchanged. A judge's badge also qualifies, so this alone does not justify uptake.

**Uptake.** `hold U r i` is what `i` says together with what is said by those it stands on, and so on. Then:

- error passes only to those who stand on it (`hold_sub`);
- mutual uptake parts nobody (`hold_mutual`);
- it respects both kinds of blindness (`hold_blind`, `hold_fair`).

**Smallest example** (`uptake_decides`): two situations, two parties, one saying `{0}`, the other `{1}`.

| Uptake | Result |
|---|---|
| none | undecided |
| first stands on second | first wrong, second not |
| mutual | both wrong |

In the second row the first cannot keep both its saying and its uptake; `{0}` itself is not refuted. Either saying's being taken back clears it, as does dropping the uptake.

**Uptake is not repetition** (`uptake_not_repetition`): the two part when the other party takes its word back.

**Challenge** (`holds_out_iff`). A party can answer every question and remain coherent iff it was coherent already.

**The question determined** (`who_is_right`). A dispute determines the question "who is right?", whose acceptable answers in a situation are the parties whose holdings are all so there.

- In the corpus's `mentionSome`, `s` settles it iff `s` lies within some party's holdings.
- A party is wrong iff it is an acceptable answer nowhere.
- This is acceptability *given* the situation; which situation obtains is not derived. Every acceptability relation arises so (`every_acceptability`).

These are close to unfolding.

## 4. What attribution contributes

- **It makes "a party is wrong" possible.** `pooling_loses`: pooled sayings do not tell whether anybody erred. Two rival sayings convict a single speaker; of two speakers they show only that one erred.
- **It works across time.** `changed_mind`: one who says `p`, takes it back, then says a rival `q` is coherent throughout and has certainly erred, though not *when*. Taking back cures a present fault, not the record.

So something is privileged after all: the record of who said what, not anyone's word about what is so.

## Still assumed

- The order, its absurd combinations, and situations.
- That splitting situations is idle.
- That the record of sayings, owners and uptake is itself undisputed.
- That uptake is a relation and not a further content.
- That being challengeable means being able to answer *every* question in full. This is the strongest clause of `Standard`, and it forces situations in.
- In sections 2 and 3 a party's sayings are merged into one content.

## What resisted

- Finding a coherent party wrong without counting or privilege. For two parties in contradiction it is impossible. For three or more, blind rules exist; I have not shown that all of them count.
- A reason to stand on someone's word. Nothing derived says when uptake is owed.
- A canonical culprit inside one party's conflict.

## Next problem

The record is now the privileged thing. Let sayings be about the record too: "you said `p`", "I took that back", "I never relied on you". Does the same standard, applied to disputes about who said what, reach a stable verdict, or must some sayings be beyond dispute by being made in everyone's presence?

## Exposure

A line count printed names and sizes of files in `fixed/N2` and `fixed/N4`; their contents were not opened. An index of stored notes and a task list were shown, not used.
