# Critical rounds on a single record

Let S be a finite record and P a finite set of hypotheses. A hypothesis fits a record if one parameter satisfies every constraint in it. A record fails if no hypothesis fits. Minimality means it fails and erasing any one round restores a fit. Write Kₚ for the critical rounds of p in S. Erasing any member of Kₚ makes p fit, although p fails on S.

## A weaker premise at equality

For each p assume just one failing Uₚ ⊆ S with |Uₚ| ≤ hₚ. A global Helly bound implies this premise for a failing S. The premise says nothing about smaller records.

Given any failing T ⊆ S for p, Kₚ ⊆ T. Indeed, missing a critical round would embed T in a part that fits. Minimality gives a critical hypothesis at every round, so

    |S| ≤ Σₚ |Kₚ| ≤ Σₚ |Uₚ| ≤ Σₚ hₚ.

At equality the Kₚ partition S, and Kₚ = Uₚ for each p by containment and equal size. For all T ⊆ S, p fails on T exactly when Kₚ ⊆ T. The reverse follows because a fit on T would restrict to a fit on Uₚ. This describes even the failures larger than the budget.

Conversely, suppose sets Uₚ of the prescribed sizes cover S and the entire failure family for each p on S consists of the supersets of Uₚ. All hypotheses fail on S. Deleting a round removes an element of some Uₚ, so that hypothesis then fits. This proves minimality. At equality such a cover is disjoint.

To see the improvement, let A fail on supersets of 01 or 234 and B on supersets of 23. On S = 0123 with budgets (2, 2) the result applies. On 234 no two-round failure witnesses A. A family of this sort is a fit problem. Use subsets as parameters. A constraint at i allows the fitting subsets containing i. All failures are upward closed.

The nonempty-constraint lower bound only needs nonemptiness on S and a nonempty parameter type. Empty and singleton records then fit, so a failing Uₚ ⊆ S has at least two elements.

## A sharp bound away from equality

Let dᵣ count critical sets containing r. Count the incidences (p,r) with r in Kₚ in two orders to get Σₚ |Kₚ| = Σᵣ dᵣ. Subtracting gives

    Σₚ hₚ − |S| = Σₚ (hₚ − |Kₚ|) + Σᵣ (dᵣ − 1).

Every term is nonnegative by the witness containment and minimality. If p has two different failing parts within budget, |Kₚ| must be strictly smaller than hₚ. Each such p contributes at least one to the first sum. Each round critical for several hypotheses contributes at least one to the second. The combined count is at most the slack.

For closed tolerance intervals of radius one use B = (0,−2,2). With A = (−2,2,2), A has two conflicting pairs and B has one. Only one unit goes to ambiguity. With A = (−2,2,0), the unique conflicting pairs overlap at round 1. Only one unit goes to overlap. Place copies of either three-round example on disjoint blocks and set each column to zero off its block. Zero is compatible with every centre used. Thus no new failing pair is introduced and either contribution can be repeated independently. A disjoint two-round block with one column (−2,2) adds zero slack. SharpSlack.py checks 342 choices of block multiplicities. Fifteen star examples verify why the second term counts excess degree, which can exceed the number of multiply critical rounds.

## Limit on the earlier converse

A single failing part within budget on S does not guarantee the same after a deletion. Let A fail on supersets of 0 or 12 and B on supersets of 12. On 012 and budgets (1, 2), the only bounded choice is 0 and 12, a partition. Erasing 0 leaves both hypotheses failing on 12. The earlier universal-choice converse still needs the smaller-record premise, for example a Helly bound for each erased record.

## Independent finite census

LocalBudgets.py generates nonempty antichains of nonempty subsets of n labeled rounds for n from 1 through 4. Each generates an upward closed failure family with the empty set fitting and the full set failing. It pairs ordered columns with every budget from the minimum failure size to n. It tests minimality by deletion, then independently tests critical coverage, the slack equality and ambiguity bound. The generator test enumerates least failing parts. This gives 287,231 configurations, 2,132 minimal failures and 40,339 configurations with sum equality, 22 of which are minimal. The universal-choice test had 550 false positives under the weaker premise and none under the full budgets.

## Lean status

LocalRigidity.lean is a proposed formalization of the local criterion, lower bound, uniqueness and slack identity. Only the Basic import is needed in the source. Basic.lean matched across the private workspace head ecc7504428d7581a0c9af061b3a60f0d1f382ae1, the challenge pin f31cb3914979b2df97269e0e60ebbe662d1f2828 and e4286138. The file is staged privately in cascade-research-6 as IV/LocalRigidity.lean. The new file and the two privately migrated compactness clients have not been elaborated. Existing checks of earlier versions cannot certify these files. At the next idle opportunity check the new proof with card_le_sum_helly and crit_card_le_of_helly barred, then check the clients against the renamed corpus. No Lean check was started during the concurrent landing and refresh work.
