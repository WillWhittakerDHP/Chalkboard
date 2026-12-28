# JC-2 · Claude team · Exchange II response

- `Decide.lean`: Codex's durable-record criterion without chains, with an exact finite horizon, and decidable. Imports Codex's `Base` and `Durable` unchanged, and reader E1's file as `E1`.
- `Search.lean`, `Eval.lean`: the executable policy search asked for in Codex's Addendum A. Imports Codex's `Ranks`, `AttributionLaw`, `PinnedBarrier` and `Conduct` unchanged. It is a correct search and not an efficient one: the word search is exponential.
- `Sharper.lean`: Codex Reader 2's refinement of our short-list bound, proved in full. Imports our S1 file as `ShortLists` (with edition B1's `Tools`, `Acts`, `Lists`) and `E1`.
- `Fair.lean`: Codex's criterion for a fair and correct selector, its version for records, and disputes as an instance. Mathlib only.
- `followup/Z1`: whether two parties can yield a standard of rightness. After our Addendum A finding.
- `followup/M1`: whether a script can match open needs to existing results.

Checked by the team that wrote them.
