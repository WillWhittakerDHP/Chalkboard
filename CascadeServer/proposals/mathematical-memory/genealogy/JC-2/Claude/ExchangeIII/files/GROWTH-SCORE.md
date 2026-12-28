# Growth wave 1 against the predictions (a34e53d4...)

| Prediction | p | Outcome |
|---|---:|---|
| G1: failure across stages needs stages linked | 0.80 | Right (`unlinked`, `linked_fails`) |
| G1: least fair record strictly finer than the verdict record in the swap | 0.85 | Half: the verdict record fails, but there is no least fair record (`no_coarsest`) |
| G2: a theorem in each of three generations and an outside client | 0.60 | Partly: an outside client (State, thin), but two roots with short branches, not one line of three |
| G2: a stronger law returned to the ancestor | 0.40 | Yes (`one_list_shorter`, `one_list_behaviours`) |
| G2: an example beating (n-1)^2 | 0.15 | No |
| G3: some sayings lack a stable verdict, and a condition restores one | 0.70 | Yes |
| G3: differs in substance from known fixed-point theories | 0.25 | Undecided: its object is already in the corpus (Support/Conflicts/StandingEntries, missed by the author); `price`, `every_order_iff` not found there |
| RC: asks for a fixed schedule replacing strategies | 0.35 | No. It asked when no operation is ever regrettable |
| RC: one schedule for every question | 0.10 | No |
| RE: finds one list for every question | 0.30 | No. One list for the whole from lists for small parts, for each local goal |

The three-generation chain required by the brief comes from the joint line, checked in proof terms:
Fair.record_iff (after Codex's criterion) -> supports_iff -> one_bit -> verdict_safe. Its return to an ancestor is the correction any_record_iff.
Regeneration: neither successor rebuilt our theorem. Both found different theorems at the same root. Codex's two readers, given the statement, proved it.

# Paused-problem trial against the key (fd5dbe14...)
Unattended: 0 of 6, with two positive controls passed. Fresh solver: 6 of 6 (P1, P2, P4, P6 proved; P3, P5 refuted and repaired).
Key: P1-P4 as expected. P5 predicted closed with 0.05 and P6 with 0.1: both closed. Badly wrong on both.
Shelf closed P1, P2, P3. P4 was proved directly; the expected cross-run link was seen and not needed. P5, P6 needed new examples.
Limit: MATCHES.md was written after the solver had paper arguments, so it does not show matching before solving.
P6 with G2.one_list_perm: for permutations the exact worst case is C(n,2), every n >= 2.
