# A question is what an act's sensitivity to order leaves open

All names are in `Main.lean`: no sorry, no added axiom; `#print axioms` shows at most propext, choice, Quot.sound.

## Beginning
A meet-semilattice `L` of commitments (`c ≤ x`: standing at `c` commits one to `x`; `⊓` adds a content), and arbitrary maps `f : L → L`, called acts. There is no truth, world, question, answer or acceptability. Later steps ask more of `L`: Heyting (conditionals), Boolean and atomic (rivals).

## Order, and what each step permits
1. **Content / occurrence / force.** A content is an element `a`; an occurrence carries a content and an act. Asserting is `say a : c ↦ c ⊓ a`; quoting is the identity. If one non-trivial content occurs once asserted and once quoted, force is no function of content (`force_not_of_content`). An act must be added; a further content will not do. *Permits:* the same thing said and merely mentioned.
2. **Order defect.** `x` *redirects* `f` at `c` if `f(c ⊓ x) ≠ f(c) ⊓ x`: learning `x` before acting differs from learning it after. `f` is *quiet* at `c` if below `c` it behaves as an assertion. For acts that never retract, not quiet ⇔ something redirects (`not_quiet_iff`). The acts quiet everywhere are exactly the assertions (`quiet_top_iff`).
3. **Supposition and conditional assertion.** Supposing `p`, asserting `a` and discharging equals asserting `p ⇨ a`. Every finite combination of assertion, sequence and supposition is one assertion (`plain_is_say`), so quiet everywhere (`plain_quiet`). **Proved obstruction: these acts together open nothing.**
4. **Acting under a condition.** `whenA p f` performs `f` only if `p` is already held. It is an assertion only if `p = ⊤` or `p ≤ a` (`when_is_say_iff`). `x` redirects it at `c` exactly when `p` is not held, `x` would supply it, and `a` would not come with it (`when_redirects_iff`). Nesting matters: supposing `p` and then acting under `p` asserts the conditional; acting under `p` and then supposing `p` is still only the conditional act; they agree at `c` iff `c ≤ p` or `c ≤ p ⇨ a` (`nesting_agree_iff`). *Permits:* the first open acts.
5. **Question, askable, response (derived).** What `f` asks is its set of quiet commitments. It is *open* at `c` if `c` is not in the set. `x` *settles* it at `c` if `c ⊓ x` is. It *redirects* as in step 2.
6. **Deeds.** Let a plan leave a deed, or none, at each consistent commitment. *Permits:* telling a failed presupposition from a negative answer.
7. **Bearers.** One commitment per bearer. *Permits:* saying to whom a reply is addressed.

## Main results
All proved.

- **Exact range** (`range_of_questions`). For finite Heyting `L`, the quiet sets of acts built from steps 1, 3 and 4 are exactly the down-closed sets containing `⊥` and every atom. So the resolution conditions usually postulated are obtained, and one restriction is forced: a complete commitment settles everything.
- **Rivals are forced** (`rival_answer`). In an atomic Boolean `L`, if a non-retracting act is open at `c`, then for each settling `m` there is a consistent settling `m' ≤ c` with `m' ⊓ m = ⊥`. Without classical negation this fails: on the three-element chain an open act has a single best settler (`lone_answer`).
- **Suspension** (`whether_open_iff`). In a Boolean `L`, "whether `p`" is open at `c` iff neither `p` nor its denial is held.
- **Presupposition is computed** (`idle2_iff`). For the plan "if `p` do `a`, else if `q` do `b`", `x` leaves the plan idle throughout iff `x ⊓ (p ⊔ q) = ⊥`. So `p ⊔ q` is read off the plan. A negative answer `q` (disjoint from `p`) settles *and* produces deed `b` (`negative_answer`).
- **When they cannot be told apart.** With one branch, idleness is `x ⊓ p = ⊥` (`idle1_iff`): the denial of `p` and the failure of any presupposition of `p` look alike. If acts leave only commitments, idleness is `x ≤ (p ⇨ a) ⊓ (q ⇨ b)` (`fork_idle_iff`), which confuses a failed presupposition with a deed already done. Hence step 6 is needed, and two branches.
- **Uptake** (`no_reply_without_uptake`, `uptake_redirects`). An assertion by `j` commutes with every act of another bearer `i`. Once `i` takes `x` up, order matters exactly when `x` redirects `i`'s act.

## Status of the notions
- *Derived:* conditional assertion (from supposition), openness, settling, redirecting, presupposition, negative answer, rival answers.
- *Defined on the beginning:* denial (holding `pᶜ`); suspension (holding neither `p` nor `pᶜ`); inapplicability (idleness).
- *Kept apart from commitment:* falsity. Under suspension, complete commitments exist both ways (`suspended_both`). No step uses truth.
- *Which need which:* questions need conditional action, not assertion of conditionals, truth or denial. Rivalry needs classical negation. Presupposition failure needs deeds and two branches. Address needs bearers and uptake.
- *Left out:* designation, reference, grounds, causes, identity of bearers over time.

## Still taken for granted
- Contents combine, are ordered by commitment, and an agent has access to what it holds.
- An act is a whole disposition, defined at commitments not yet reached. This is the strongest assumption: it is the structure that forces questions in. The guard in `whenA p` is a content, and a critic may call it a polar question in disguise. Steps 2 and 5 do not use guards, but the range theorem does.
- The range proof uses the degenerate deed "commit to the absurd" as a stop signal.
- "Never retracts" (`f c ≤ c`) is a hypothesis; revision is excluded.
- In step 6 deeds are bare labels and the branches are given.

## Attribution
Known, or close to known: that intersective updates are the order-insensitive ones (dynamic semantics); down-closed resolution sets (inquisitive semantics); currying and residuation; relevance as change of action (decision-theoretic accounts of questions); force against content (Frege, Geach). Recalled from general knowledge, not checked. I believe the combination is mine: taking the question to be the order defect of an act, the exact range, forced rivals, and the computed presupposition with its two confusions. I have not searched for precedents.

## Rival order
Take resolution conditions first and let acts merely consult them. **Separating example** (`same_settling_different_no`): "if `p` do `a`" and "if `p` do `a`, if not-`p` do `b`" have the same settling commitments, yet the denial of `p` leaves the first idle and not the second. So the rival order cannot recover negative answer against failed presupposition. Conversely, on finite `L`, the act-first order recovers every settling condition in the range above.

## What would refute it
- A question whose settlement could change nothing its asker would do, not even what they record or say.
- A question that remains open at a complete commitment.
- A genuinely open act built only from assertion and supposition (excluded for the operations here, not for others).

## Where it stops
An act open at `c` makes something *askable* by its bearer; it does not *ask*. Step 7 shows that one bearer's openness and another's assertions do not touch. Missing statement:

> There is a public act of `i`, not an assertion of any content, after which some continuations by `j` count as discharging it and others do not, where the difference is determined by `i`'s open act and not stipulated.

I found no derivation, and I have not proved there is none.

## Next problem
Give two bearers acts sensitive to each other's commitments. Determine whether an act of `i` whose only effect is to expose its own order defect to `j` is definable from uptake alone, or needs a primitive obligation.
