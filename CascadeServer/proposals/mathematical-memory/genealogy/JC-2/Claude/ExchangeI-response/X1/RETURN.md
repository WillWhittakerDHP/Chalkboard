# X1: settling two questions together

**Verdict.** L2's and L4's criteria are the same criterion. C2's `Local`, applied to questions about the original situation, collapses: it holds exactly when no test changes anything. The given-pair problem has an exact answer, and a usable sufficient condition strictly weaker than `Local`.

Everything marked *proved* is in `Main.lean`: no sorry, no added axioms; `#print axioms` shows at most `propext`, `Classical.choice`, `Quot.sound`. Check with `EXTRA=<X1>/ov ../../bin/leanv Main.lean`. `ov/` holds byte-identical copies of the three fixed files, compiled.

## 1. How the three are related

| condition | original against present |
|---|---|
| `Local (tracks M)` (C2) | the present situation **is** the original |
| `Lossless` (L2, L4) | given equal reports, *indistinguishable now* implies *indistinguishable originally* |
| `Master` (L2), "which origin?" (L4) | some one run fixes the original up to indistinguishability; the present is irrelevant |

- **Break** (`local_tracks_iff`, proved): `Local (tracks M) ↔ ∀ e x, M.effect e x = x`. So C2's `adaptive_pair` covers only tests that leave the case alone, as `settled_pair` does. *Calculation:* start from the single tracked pair (x,x) and apply test e. Some branch always still contains origin x, so `Local` forces (x,x) into the branch of e, whence e·x = x. `conjunction_iff` is correct. But its "all lower goals" include goals about the present.
- **Same criterion** (`which_iff_master`, `conj_iff_freeConj`, `lossless_agree`, proved): translate a world into a system with "look" and silent changes. L4's `Which` is settleable iff L2's `Master` holds on all situations. On finite worlds the conjunction laws for demands and for arbitrary questions therefore hold together, and the two notions of lossless agree.
- **C2 can state L2's questions** (`solvable_iff_cov`, `solvable_iff_adaptive`, proved), including those with several acceptable answers.

Implications, all proved:

- No effect ⇔ `Local` ⇒ `Lossless`.
- `Local` ⇒ conjunction free on **every** promise.
- `Lossless` ⇒ conjunction free on finite promises (L2). There, free conjunction ⇔ `Master` (L2).

Separations, all proved:

| example | shows |
|---|---|
| `swap` | lossless, not `Local` |
| `kill` (L2's) | conjunction free on every promise, not lossless |
| `rival` (either of two bits readable; the other then appears after an unbounded delay) | lossless, conjunction **fails** on an infinite promise |
| `bits` (infinitely many harmless tests) | conjunction free, **no** master: L2's equivalence needs its finiteness |

## 2. One given pair

Call `G` *kept* if no reduction leaves it. Answers about the origin are always kept (`common_kept`); answers about the present need not be.

- **Exact at a position** (`pair_iff`, proved). If `G` is kept,
  `Cov R (G ∩ H) s ↔ Cov R H s ∧ Cov (keeping R H) G s`,
  where `keeping R H` retains the reductions all of whose outcomes leave `H` settleable. So: settle `G` by steps that never forfeit `H`.
- **In L2's words** (`both_iff_after`, proved): both are solvable on `P` iff some inquiry settles `Q` on `P` and leaves `Q'` solvable. `Lossless` demands this of every inquiry and every question.
- **Symmetry** (`pair_symm`, proved): if both goals are kept, `G` can be settled while protecting `H` iff the reverse.
- **Boundary** (`pair_needs_kept`, proved): on 0→1→2 with goals {1}, {2}, the right side holds and the left fails.
- **Exact at all positions, no hypothesis** (`pair_everywhere_iff`, proved): a pair is always jointly settleable iff there is no nonempty *commitment trap*, a set of positions with both goals open and not both reached, in which every step keeping both open can stay.
- **Useful sufficient condition** (`both_of_undoable`, proved): if `Q` can be settled using only *undoable* tests (after each report some inquiry leads back to an indistinguishable situation), it is settled together with **every** solvable `Q'`, on any promise, however destructive the other tests. On finitely many situations every injective test is undoable (`undoable_of_injective`). This is strictly weaker than `Local`: `flip_separates` gives a system neither `Local` nor lossless where it applies.
- **No bounded test** (`pair_not_local`, proved): for every n there are n+3 situations and two questions, each settled everywhere by one test, jointly solvable on every proper part of the promise and not on the whole. So joint solvability on smaller promises never decides the pair. Other forms of condition are not excluded.

## What is standard (from memory, unchecked)

`Cov` is an inductively generated cover with finite-depth trees. `Local` is the localization, or coverage-stability, condition. `conjunction_iff` is the familiar fact that such a cover respects meets of lower sets, i.e. gives a nucleus. I claim none of that. `pair_iff` is an elementary induction and may be known as safety-constrained reachability. `local_tracks_iff` concerns C2's application, not the general theory.

## What resisted

- `pair_iff` is exact but refers to the settleable region of `H`; it is a recursion, not a condition readable from single tests.
- Undoability is not necessary: in `kill`, looking cannot be undone, yet conjunction is free (argued).
- I found no replacement order on tracked positions making a `Local`-style condition exact for all questions about the origin. That is a failed route, not an impossibility.

## Next problem

On infinite promises neither `Master` nor `Lossless` is exact. Find the condition for free conjunction there; `bits` and `rival` must fall on opposite sides.

## Exposure

None from files. My starting context showed titles of some stored memory notes and of the coordinator's task list; I opened none and used none.
