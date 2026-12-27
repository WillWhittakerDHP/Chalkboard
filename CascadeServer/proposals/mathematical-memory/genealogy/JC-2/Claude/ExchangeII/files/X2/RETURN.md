# X2. C4 examined against C1

`Main.lean` imports C4's `Evidence` and C1's `Main` (as `C1`), both unchanged, compiled into `dep/`. Check: `EXTRA=…/lines/X2/dep leanv Main.lean`. No `sorry`, new axiom or `native_decide`. "Proved" means in that file.

## Claims examined

1. One relation, `T e x o x'`, is enough; everything else is a choice of situation or act.
2. "Drop effects and strategies lose their advantage on finite states."
3. The unexamined prediction: if only readings are uncertain, lists suffice.
4. The oracle, and other translations, lose finiteness.

## 1. Records of adaptive inquiries

**C4's own notion fails.** `replay` names the acts done and the readings kept, but not the plan. On C1's example with the first reading lost, it leaves both answers. Exactly: `replay` is what is possible when *some* plan was followed and we do not know which (`replay_iff_some_plan`, proved).

**No new primitive is needed.** Let the situation carry the plan, with one act, "go on", which reads the pair (act chosen, reading). Its transcripts are the plan's runs (`runs_iff_driven`, proved). What must be added is two choices:

- the situation is a whole run: start, course, end, reply;
- an entry has two places that can be lost separately, the act and the reading. C4's `Entry` can lose only the reading.

**Survival law** (`record_survives`, proved). Take any acts, any family `Γ` of runs, any issue closed under subsets about start, end, reply or course, and any set `L` of lost places. The issue stays settled iff at each run some smallest sufficient set of places avoids `L`. No finiteness is assumed: finitely many places always say what any set of places says (`part_finite`).

**It returns C1's law.** For a fixed list, losing readings from the record is losing tests (`fixed_record_iff`), and the two right-hand sides agree (`fixed_grounds_iff`). `c1_law` is C1's `sufficient_sdiff_iff` with the same hypothesis and conclusion, obtained from C4's `least`. All proved.

**It explains `choice_is_evidence`** (`ChoiceSpeaks.explained`, proved). At every run, "which act came second" is alone a smallest sufficient set. So *every* reading can be lost, not only the first. The choice at date `n` is fixed by the readings before `n` (`choice_of_readings`, proved). So a choice is evidence only about earlier readings that were lost, and only if the plan is known.

## 2. Refuted: "drop effects and strategies lose their advantage"

`blocking_needs_choice` (proved): four situations, nothing changes, at most one outcome per act. A box has contents and a mode; each of two readings can be performed only in its own mode. Reading the mode first settles the contents; every fixed list is blocked or uninformative. So blocking alone makes choice necessary. The proposal's sentence is wrong; its theorems, about tests never blocked, stand.

## 3. The prediction: true without blocking, false with it

Search first (`search.py`, 60,000 random models per row, 3–4 situations; counts are of models where a strategy settles and the start is unsettled):

| | lists suffice | no list |
|---|---|---|
| never blocked, effect a function | 16,063 | 0 |
| blocking allowed | 9,696 | 397 |
| never blocked, effect noisy | 13,974 | 46 |

Random sampling, not exhaustive.

`lists_suffice` (proved): `S` finite and closed, every act open on `S`, effects functions of the situation, `I` closed under subsets and preserved. Then `Win T I S ↔ ∃ w, Fixed T I w S`. Acts and readings may be infinite in number. As C4 states it, without excluding blocking, the prediction is refuted by the box above.

*Why.* An act turns a state of `n` situations into states inside one image of at most `n`. So unsettled states of full size never multiply. Follow the winning plan for one of them until it is settled or shrinks, then the next; then treat smaller states. A noisy effect can turn one state into two of the same size, which is where C4's `door` escapes.

Consequences, proved: noisy undisturbing tests, never blocked, need no strategy on a finite state (`noisy_still_lists`), so C4's open case closes (`effect_is_needed_noisy`).

## 4. Finiteness

- *Oracle.* For finite `X, E, O`, start C4's own acts `settled` from courses that run out after `2^|X|` acts. The starting family is finite and no verdict changes (`oracle_finite`, proved; needs `∅ ∈ I`).
- *Fixed lists.* In place of the envelope `X × List O`, carry only what the readings leave possible: `X × Set X` (`fixed_is_known`, proved; needs `∅ ∈ I`).

*Condition (argued):* a translation keeps finiteness when what it carries matters only through the state it leaves, or only up to a horizon.

**What is lost** is feasibility, not a capability. `verdict` ranges over all subsets, now of a far larger set. I did not run it on either translation.

## What resisted

- `record_survives` assumes that a loss leaves a visible gap at a known date. An entry deleted unnoticed is not covered.
- The law says when a record survives, not how to find a plan whose record will.

## Next problem

Plans made to withstand loss. Given `k`, when is there a plan whose record still settles the question after any `k` places are lost, and can such a plan use fewer acts than every list with that property? Choices repeat earlier readings at no cost.

## Exposure

No forbidden file was opened. The session showed me, unasked, an index of the user's memory notes, two coordinator reminders and a four-line task list; none was used.
