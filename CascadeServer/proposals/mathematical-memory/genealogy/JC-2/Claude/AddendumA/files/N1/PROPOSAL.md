# A question is a place that has been pointed to and not filled

All results named below are in `Main.lean` (no `sorry`, no new axiom, no `native_decide`). `small.py` first checked the transfer law on all states with at most 4 places.

## The beginning

A set X of **places**, with identity, and a **state**: a partial map f : X ⇀ X. Read `f q = p` as "p stands at q". Three commitments are hidden here:

1. what stands at a place is itself a place, so occupying is also designating;
2. a place has at most one occupant;
3. we can tell places apart, though no place has any mark of its own.

There is no type of answers, situations or questions, and no relation of acceptability. Every possible answer is itself a possible subject of a question.

## The order, and what each step permits

1. **Vacancy.** f p is undefined. This permits rivalry: p is vacant iff f has two growths, equal away from p, with no common growth (`vacancy_iff_fork`). The alternatives are derived, not supplied. They depend on commitment 2: if occupancy is an arbitrary relation, any two growths have a common one (`no_rivals_without_single_occupancy`).
2. **Open question.** p is vacant *and* something already placed designates it. This permits two different exits (`settled_or_lapsed`): p gets an occupant, or every attribution that designated p is withdrawn. The second is failure of presupposition. If the state only grows, only the first can happen (`growth_only_settles`).
3. **Question from a standpoint.** `Asked f q p`: following occupants from q ends at the vacancy p. This is unique when it exists. In a finite state, each place leads either to exactly one question or into a cycle (`pursuit`, `not_asked_of_cycle`). An infinite state can do neither (`regress`).
4. **Response.** Placing o at p. It **addresses** the question from q when p is the place asked from q. A response at any other vacancy leaves that question exactly where it was (`elsewhere`).
5. **Settling.** See the main theorem.
6. **Stopping.** A set T of places at which asking may end. This is *not* derivable; see below.

## Does every question need an earlier attribution?

I quantified over *every* rule Q that selects places from a state and commutes with renaming places ("uniform"), not just my own.

- With no attribution, Q is empty or selects everything (`before_attribution`). So one question needs no earlier attribution: the indiscriminate one.
- A uniform question that selects some places but not all needs an earlier attribution (`discriminating_needs_attribution`). In any state, untouched places are selected all together or not at all (`fresh_all_or_none`).
- A standpoint adds exactly one distinction, here/elsewhere (`before_attribution_from`). So "what is here?" is specific and needs no attribution (`here_question`), but it does need a standpoint.
- One attribution permits a specific question about somewhere else (`one_attribution`).

So the claim "every question needs an earlier assertion or attribution" is false. What is true: a *discriminating* question needs something earlier that breaks the symmetry between places. An attribution does it. So does a standpoint, or a standing law (see the rival).

## Main theorem

Let p be the question asked from q in f. After responding with o:

**Transfer** (`response_transfers`). r is asked from q afterwards iff r was asked from o before and r ≠ p.

A response does not end a question. It hands it on to whatever the response itself leaves open. Hence, for finite states:

**Settling** (`settles_iff`). Nothing remains asked from q iff o already led back to p, or o already led into a cycle. Pursuit from q then runs into a cycle (`final_is_circular`).

**Rest** (`rest_iff_stop`). If X has at least two places, a finite, non-empty, non-circular state whose open questions all lie in T exists iff T is non-empty. Relative to T, the response o settles iff o already led to a member of T other than p (`settles_to_stop`).

This is the classical trilemma, obtained as a theorem about settling derived questions.

## The obstruction: where acceptability is forced in

`stop_rule_blind`: if T is computed from the state by any uniform rule, then for places o, o′ not yet touched by the state, responding with o stops iff responding with o′ stops. So this beginning can say what a response *addresses*, *hands on* and *excludes*, but no rule drawn from it can prefer one new response to another. A distinction between acceptable and unacceptable new answers must come in as extra structure on places. This is proved for uniform rules, not a failure to find one.

**Exact missing statement.** Exhibit a structure S on X, not mentioning responses or stopping, and a rule T uniform under Aut(S), such that for some f, open p and fresh o, o′: o ∈ T(f[p↦o]) but o′ ∉ T(f[p↦o′]). By the argument above, S must have no automorphism that fixes f and swaps o with o′. (This last step is argued, not formalised.) Merely having such an S is cheap: a marked subset works. The open part is one that is not acceptability renamed.

## Notions

- **Used:** identity, distinction, position and occupant, designation.
- **Derived:** rival alternatives, open question, presupposition (as a designating attribution whose withdrawal voids the question), response, addressing, settling.
- **Only a reading:** "attribution" and "grounds". Nothing in f separates "p is the bearer's determination", "p is its source" and "p is its ground".
- **Left out:** observation, content against occurrence, quotation, assertion as an act, denial, falsity, suspension, inapplicability, commitment, supposition, conditional assertion, acting under a condition.
- **Not reached:** the *act* of asking. The construction gives what is there to be asked, not that anyone asks it.

## Still taken for granted

The three commitments above; finiteness for `pursuit` and settling; that a notion of question should be uniform; and that the question from q concerns the *end* of the chain rather than its first gap. Here these coincide; with several occupants per place they would not.

## Rival order

Begin with moves and a symmetric relation of exclusion, with no attribution. A question is a move still in contention: some move excludes it, and neither is ruled out by what has been done. **Separating example** (`rival_separates`): three moves, 0 and 1 exclude each other, 2 excludes nothing. Before any move is made, {0,1} is contested and 2 is not, so there is a discriminating question at the empty state. In my order that is impossible; here the exclusion law already discriminates.

The orders are related: every symmetric irreflexive exclusion arises from differing occupants at a shared place (`exclusion_from_places`). But the assignment that produces it is itself prior occupancy.

## Known mathematics

Finite partial self-maps and their trees and cycles are standard; invariance under renaming is the usual permutation argument (nominal sets, Fraenkel–Mostowski); an open question is formally a dangling reference or unbound logic variable; the trilemma is Agrippa's. The mathematics is elementary; what is offered is the order, the test over all uniform rules, and the location of the obstruction. No literature was consulted, and I claim no novelty.

## What would refute the account

- A specific question at an empty state, with no standpoint and no standing law, that is not smuggled discrimination.
- A clear case where a response settles a question without circle, regress or stopping place.
- A clear question that cannot be put as one vacancy. Yes/no questions are the likeliest: here they need two rival occupants singled out beforehand, which a vacancy does not do.

## Next problem

Allow two maps on the same places, f (what stands where) and g (another state, a second source). Disagreement, f p ≠ g p, is then definable without truth. Does disagreement between two states supply a non-renamed S for the missing statement, and does it yield denial and yes/no questions?
