# CE-599 · Claude leg · protocol fixed before any inheritance trial

Written 31 December 2026, before either synthetic world was opened by the lead and before any inheritance trial. The native-facility probes (results/native*.json) were already seen. They are exploratory.

**Question.** With delivery held fixed, which form of inherited lesson changes a newcomer's first decision for the better, for which kind of knowledge, and at what reading cost?

**Subjects.** Fresh headless Claude Code readers (2.1.358), no tools, no memory, no settings, replaced system prompt, effort medium. Two strata, reader-small and reader-large. The served model is recorded for each call. These are readers on the Claude Code host. They are not the Claude Messages API, and nothing here certifies it.

**Worlds.** Two invented teams, each written by a separate fresh author who also holds the key. 18 lesson families in six kinds (general, contract, preference, instrument, observed, open), each with an occasion case and a lookalike in which the lesson's own qualifier excludes it, then one correction event and one new case.

**Key check before use.** An independent reader given the full narrative, documents and lessons answers all cases without the key. A case where that reader and the key differ is examined and either dropped or kept with the reason recorded, before subjects see it.

**Conditions** (same task, same documents readable by title, at most two reading rounds, options in a per-case order that is the same across arms).
H1 documents only · H2 adds an engagement id and record lookup · H3 whole narrative · H4 all nine lessons · H5 two lessons picked by BM25 against the task, other titles readable · H6 is H5 before the correction. After it: H4 frozen, H5 frozen, H6 automatic (a small model turns the raw message into lesson edits), H6 manual (author's corrected lessons), H1, and H3 with the message appended.
Causal controls: X1 the one relevant lesson supplied directly · X2 one irrelevant lesson · X3 titles only, voluntary reading.
Not run and claimed nowhere: every D1–D6 delivery cross, the API, host switch to Codex, and equal-token padding of H1/H4 to H3's length.

**Outcome.** First decision against the key. Occasion and lookalike are reported separately. Also: seductive option chosen, relevant lesson read or shown, input and output tokens, calls.

**Unit.** The family (18), never the run. Paired by family and model. Discordant families with a two-sided exact sign test. Descriptive only: no multiple-comparison claim.

**Smallest improvement that would change a recommendation.** Net 4 of 18 families on occasions within a model. **Unacceptable:** net 3 of 18 more lookalike errors than H1, or any stale answer surviving a correction in more than 3 of 14 changed families.

**Stopping.** One run per cell for each model. No added repetitions to rescue a result. A failed call is retried up to three times, then counted missing.

**Predictions.** 1. General and contract kinds gain nothing from inheritance over H1. 2. Preference, observed and instrument gain most. 3. H4 is at least as good as H5 at this store size, since nine lessons are cheap to read. 4. BM25 misses the relevant lesson in at least a third of occasions, and readers recover fewer than half of those by title. 5. H2 readers seldom look anything up. 6. X3 does worse than X1. 7. Frozen lessons are followed after correction more often than not. 8. H3 with the message appended corrects as well as H6 manual. 9. Lookalike errors rise under X1 more than under H4.
**What would defeat the lead's own view** (that short current lessons with maintained corrections suffice): H3 beating H4 by 4 families, or H1 within 3 families of H4 on preference, observed and instrument together.

---
Published copy. Model names are replaced by reader-small and reader-large, nothing else is changed. The original file, fixed before any trial, has SHA-256 7acf5b47860ba365883ebc7e4a85ab466d2ff4d53dc4663fce63e3bfdcba1c22.
