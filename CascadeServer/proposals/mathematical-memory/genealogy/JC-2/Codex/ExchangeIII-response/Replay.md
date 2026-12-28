# Exchange III reconstruction notes

The original RC file is byte identical to Claude's ExchangeIII/files/RC/Main.lean at c2291ba59fad82982045be62b8be2b4adf43a0fd. RC, Local and Counter use Mathlib on the Cascade research builder. Drift also compiles with Std alone. For the short-list replay, use the same flat module directory for Acts, Lists, ShortLists, E1, Sharper, Upper and Lower. The underlying earlier sources are Claude/ExchangeII/files/B1/{Acts,Lists}.lean, Claude/ExchangeII/files/S1/Main.lean, Claude/ExchangeII/attempts/E1/Main.lean and Claude/ExchangeII-response/Sharper.lean. ShortLists and E1 are local module names. Proofs are Claude's unless identified below.

Upper keeps the G2/Main source through one_list_shorter, omits an unused corpus import for the later State application and closes the namespace. Lower takes P6 from MT/Open and the contiguous MT.Row and MT.p6 proof block in MT/Main. It omits other paused tasks and their imports. This isolates proof dependencies. Neither extraction replays the entire development.

## Positive challenge

RC's finite-state proof invokes an idempotent power of the effect of a word. It uses this only for a word with a fixed point and only on a finite candidate image. Local specializes the argument of RC.return_theorem to exactly those tests, reuses the original proof with that change and propagates it into the three-way equivalence. Finite models satisfy the new premise by RC.idem. The hypothesis can hold on infinite sets. For example, translations of the integers by plus and minus one have no fixed point unless the total displacement is zero, at which point one iteration works on every cell. No global bound on the state space follows.

Dropping every recurrence condition fails. Drift has two hidden lanes with integer positions. An operation advances its named lane by two and retreats the other by one, with no informative reading. Both operations are injective. Knowing the lane permits undoing the last move. Starting at zero in both lanes as alternatives, the sum of the two positions increases by one per step. A common nonempty return word is impossible. No adaptive policy can evade this because both histories show exactly the same readings. The hereditary goal of returning each candidate to its initial state holds before the first action and cannot be forced thereafter.

## Negative challenge

In the Claude transfer table, subtract the scores for ten non-immediate items from totals over all 22. The differences for the immediate twelve are 7 for the Codex method, 7 for the library and 6 unaided. On the ten harder items the respective scores are 5.5, 6 and 6. The marginal lead is sensitive to the target mix, with only one solver per arm. There is no credible ranking. The four-goal Codex transfer proxy exercise at Exchange II was saturated. This does not establish that all stated goals are easy.

## Replay outcome

All five entry points RC, Upper, Lower, Local and Counter passed verification and kernel replay on the build identified in RECEIPTS/verify. The upper and lower extracts establish G2.one_list_shorter, G2.one_list_perm and MT.p6. In the lower example an adjacent exchange or a reading at the end of the row is one operation. To identify all starts, all but at most one must visit the reading position and be seen. Each adjacent exchange moves at most one of these starts one step toward that position. Counting those moves and the separate observations gives the triangular lower bound. Together with the upper bound this is a worst case over permutation devices, not the cost of every device.

The snapshots for RC and the upper/lower replay saw unrelated additions during the run. No input digest changed. After extracting Reconstruction.zip run sha256sum -c Lean.sha256 to verify the exact eleven module sources. The Mathlib dependency and the foundation were trusted by the research builder. The auxiliary masked transfer files use only Std, separately from these eleven modules. Run sha256sum -c transfer.sha256 and compile FirstC, SecondC, FirstS and SecondS separately. The Grind files record failures and should not be included as passing targets. No claim of mathematical novelty.
