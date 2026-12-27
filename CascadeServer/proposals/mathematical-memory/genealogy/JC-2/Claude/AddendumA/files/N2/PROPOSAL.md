# The turning bearer: attribution, and what it leaves open

## Beginning
Bearers `I`, which can be told apart; finite collections of them; orders in which they are taken; and a condition `F` on collections that is upward closed (once it holds, adding bearers keeps it) and fails on the empty collection. No answers, acceptability or questioner.

One construction. Take the bearers of `A` in an order `l`. The **turning bearer** is the one whose addition first makes `F` hold (`Pivot F l i`).

## Order, and what each step permits
1. **Condition and order give a single bearer.** If `F A` holds, every order has exactly one turning bearer (`pivot_exists`, `pivot_unique`). An outcome can be charged to one bearer although several would suffice.
2. **Forget the order.** The bearers that turn under some order are exactly the members of minimal supports (`pivot_iff_support`).
3. **Compare.** No order is needed exactly when some `i` in `A` satisfies `F B ↔ i ∈ B` for all `B ⊆ A` (`order_free_iff`).
4. **Openness is derived.** For a held pair `(F, A)` there are three cases: no turning bearer under any order, exactly when `F A` fails (`no_pivot_iff`); the same bearer under all orders; or several. These are inapplicable, settled and open. Alternatives are computed from `F`, not listed in advance.
5. **Reports.** A report is a restriction on orders. It addresses the open case if it removes an alternative and settles it if one remains. "2 comes first" removes nothing for `0 ∨ 1` (`idle_report`), so irrelevance is derived too.

## The four uses under one construction
| Use | Condition | Restriction |
|---|---|---|
| property to subject | "a bearer with value v has been met" | supports are single |
| claim to source | "a source of content c has been met" | same |
| support to grounds | any upward closed `F` | supports may be joint; order dropped |
| outcome to what brought it about | any such `F` | order kept |

For the first two, forgetting order gives exactly `i ∈ A ∧ x i = v` (`met_support`). Supports are always single exactly when `F B ↔ ∃ i ∈ B, F {i}` (`singly_borne_iff`). Only then can grounds be turned into properties of separate bearers without loss.

## The barriers
The arresting barrier is the turning bearer of "a closed one has been met" (`pivot_met_iff_find`). Reordering never changes the stopping verdict under any setting (`verdict_order_blind`), but with both closed it changes the arrester.

*What recovers it.* Arrests under all settings determine the order (`arrests_give_order`), so for this attribution nothing weaker than the order will do.

*The least structure of any kind.* Let `E` be any structure on the bearers, carried along by renaming. A rule that uses `E` to choose a member of every nonempty set, and does not depend on names, exists exactly when no nontrivial renaming fixes any element of `E` (`selector_rigid`, `rigid_selector`). With `n` bearers `E` then has at least `n!` elements (`selector_card`). Linear orders attain this (argued). For two barriers this is one bit. Using names, choosing *some* barrier costs nothing; choosing the arrester still needs the order.

*When the simpler representation suffices.* With the order dropped, the arrest is determined exactly when one barrier is closed (`arrest_order_free_iff`).

## One law, or a resemblance?
All the separations obey the fibre law: an attribution survives forgetting exactly when it is constant on what forgetting identifies (`factors_iff`). 

Beyond it they differ:
- **Wrong bearer, wrong source.** What is lost is the assignment `x`. Values without bearers fix `x` exactly when all bearers have the same value (`anonymous_iff`).
- **Same verdict, different grounds.** What is lost is the setting: `{0}` and `{1}` both satisfy `0 ∨ 1`.
- **Arrest.** `F` and the setting are both kept and the attribution is still lost.

The two exact conditions pull apart on two barriers. Both closed: bearerless values suffice for bearing, but arrest is undetermined. One closed: arrest is determined, but bearerless values do not say which barrier is closed.

Symmetry causes many failures, not all. For `0 ∨ (1 ∧ 2)`, bearer 0 is fixed by every symmetry of the condition (`zero_named`), yet the turning bearer still depends on order (`zero_not_forced`).

## Rival order
Start from bearing: a relation `x i = v`, given before any order, on which several bearers may hold the same value without competing. Support is a second, order-free notion defined from `F`. Only production needs a sequence, and it is a separate primitive.

*Separating example.* Both barriers closed. On the rival, "closed" belongs to both and nothing is open. On the common construction exactly one turns, and which is open until the order is given. Neither fixes the other: `[0,1]` and `[1,0]` share a setting and differ in arrester; both closed and only 0 closed share an arrester under `[0,1]` and differ in setting.

*Translations.* Production to support forgets priority; support to bearing forgets jointness; both keep membership. Bearing to production requires an added order.

I think the rival is right about properties and sources, where the order is idle. The common construction earns its place for grounds and production.

## What attribution contributes to asking
Openness needs only a finer determination that is not constant on what is held. "Does the cart stop?", with the setting unknown, is open without any attribution. So attribution is **not** necessary for something to be open.

It does contribute an openness that verdicts cannot close. Any report that depends only on stopping verdicts under all settings removes no alternative (`verdicts_exclude_nothing`). "Which one?" therefore remains after every "whether it stops" has been answered, and its alternatives are derived.

## Still taken for granted
Distinguishable bearers; finite collections; upward closure (without it a condition may start to hold more than once, and uniqueness fails); that the order is a fact there to be reported; and *which* finer determination is of concern. Truth of a report is assumed as membership of the actual order in the restriction.

Used: distinction, identity, position, bearer, attribution, observation (as forgetting). Derived: support, openness, alternatives, addressing, settling, inapplicability. Left out: quotation, assertion, denial, suspension, commitment, supposition, conditional assertion.

## Where it stops
Structure that permits naming does not say which naming is correct. From `e`, the attributions expressible without names correspond to the bearers fixed by everything that fixes `e` (`expressible_iff`). When `e` is rigid, that is *every* bearer. So correctness must come from the rule linking order to outcome, here the turning rule, which I supplied.

An open case is also not yet a question: `(F, A)` has several turning bearers whether or not anything seeks one. **Missing statement:** a condition, in terms prior to answers, under which a held state is *directed at* closing one of its open determinations rather than merely having it. I have no proof that it cannot be derived; nothing here supplies it.

## Known mathematics
The turning bearer is the pivotal player of Shapley and Shubik; minimal supports are minimal winning coalitions, and step 2 is close to the standard account of dummy players. `expressible_iff` is the classical description of maps between orbits. The fibre law is elementary. I have not searched for the order-free criterion or the rigidity theorem and claim no novelty.

## What would refute it
A clear case of arrest or grounding whose condition is not upward closed, for example a second closed barrier that releases the first; settled production that no order represents, such as truly simultaneous joint action; or a derivation of directedness from `(F, A)` alone.

## Next problem
Let what is done next depend on the turning bearer (reopen *the* arresting barrier). Determine when two states that agree on all verdicts must be told apart by some continuation, and whether that need, rather than a posited interest, selects which open determination is asked about.
