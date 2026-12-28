# Testing and extending `Reports.joint`

**Verdict.** The theorem is correct, but it is about pairs of cells, not about policies. The missing bridge is now proved for nonempty cases. The result then extends to any family of cases, priced queries, goals that need only some of the cases, and coupled totals. It fails when cases share their ambiguity.

## 1. What their Lean says

- `Reports.joint` has no visible hypotheses. Three definitions carry it. A move touches one coordinate. Its successors are inhabited (`live`). The goal is a conjunction of two local predicates.
- Additivity needs only inhabited successors. The "covers every world" clause in `moves` serves only to stop real runs getting stuck.
- Its joint state is a pair `(A,B)`, not a set of hidden pairs. `Reports.update` treats the left side only, and `joint` never uses it. So "joint policy" in REPORT.md claims more than the Lean does.
- **Boundary failure** (`empty_gap`, proved). If the first case has no possible world, no hidden pair exists and every policy succeeds at cost 0. `joint` still charges for the second case. So its "impossible cases" may be unsolvable, but not empty.
- **Is the model right for a fixed world?** Yes. A repeated query may get a different report. One could instead fix all reports in advance along with the world. `frozen` proves both readings cost the same, provided every query has a legal report in every world.
- **Where independence matters.** Reports must be independent too, not only worlds. Take one bit per case, direct queries and at most one lie. One case costs 3 and two cases with separate lie allowances cost 6, but two cases sharing one lie cost 5. With two lies the figures are 5, 10 and 8 (`lies.py`, exhaustive search, not Lean).

## 2. The bridge (proved)

A policy maps the list of reports so far to a query or an answer. `Solves` requires, for every world in the cell and every possible run, that each query can be answered and is affordable, and that each answer is right. `ends` checks the definition: runs have at most `n` queries, and every run can be continued to a right answer.

- `bridge`, `bridge_theirs`: on a nonempty cell, a policy within budget `n` exists iff a plan does. The second uses their own `Ranks.Plan` and `Reports.moves`.
- `joint_policies`: their headline for real policies on a fixed hidden pair, from `Reports.joint`, both cases nonempty.

Prices must be positive. A free query asked for ever would satisfy `Solves` vacuously.

## 3. Extension (proved)

`family`: take any family of nonempty cases with positive whole-number prices. Let the joint goal, on boxes, amount to settling every case in some member of a collection `F` of finite sets. The optimal cost is then the cheapest member's sum.

- `all_cases`: finitely many cases cost the sum.
- `some_cases`: the policy may abstain, and its right answers need only cover some member of `F`, without saying which. The cost is still the cheapest member. "Any m of k" costs the m cheapest.
- `total`: only the sum of the answers must be right, in any commutative group. The cost is exactly that of learning every summand; the extra cost of coupling is that minus the local costs.
- `parity`: `k` bits cost exactly `k`, although each local answer alone is free. Their example is `k = 2`.

## 4. Already known (from memory, not looked up)

Additivity of deterministic decision-tree depth for independent problems, by an adversary that answers each part separately, is standard. So is the exact depth of parity. Searching with lies is the Rényi–Ulam problem. I would expect `all_cases` to be regarded as folklore. I do not recall seeing `some_cases` or `total` stated with ambiguous reports and prices, but I claim no priority.

## 5. Open

- Goals that do not reduce to settled cases on boxes, such as AND of two functions.
- One test touching several cases.
- The price of a shared lie allowance in general.
- Their discounted, weighted question. Not attempted: `family` prices queries, not worlds.

## Files

`Main.lean` compiles in seconds with no `sorry`. Every main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
