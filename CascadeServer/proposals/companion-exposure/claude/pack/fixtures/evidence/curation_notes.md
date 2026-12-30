# Curation notes: CE-598 evidence curator (participant claude-1), read 30 December 2026, 08:05 UTC

## What I read
- GitHub, REST through `gh`: the bodies of issues #39 and #40 and all 22 + 126 comments (cache in `_raw/`). The seven named comments in full. Also in full: 8176819325, 8185933335, 8195512711, 8196235567, 8208435973, 8208579164, 8213718541; and the passages on corners, equality and adoption in 8176802927, 8177242706, 8177450918, 8196914345, 8208515544, 8210032021. The rest were searched, not read.
- Evidence files at the revisions the comments link: `IV/TightTolerance.lean`, `IV/UniqueFailure.lean`, `IV/CornerReplay.py` (c726d9a); `IV/ChoiceCover.lean` (871480f); `scratch/witness/Extremal.lean` (f31cb391); `IV/E21/math/Argument.md`, `DeletionTest.lean` (4be2eb45).
- Chalkboard read tools, every call with commission CE-598 and participant claude-1: `lab_status`, `get_active_foundation` (also `changes="all"`), `search_theorems` (by name, current and adopted populations), `existing` (7 names), `inspect_definition` (19 calls, two with `release="1.1.0"`), `landscape`, `development` (Alternatives and Feedback, neither used). No write tool, no Lean, no workspace.
- Local checkouts: Chalkboard main at f2b935f (corpus sources and `dependencies.py`, which defines `exchange`) and the release repository at 50a25ed (release 1.1.0).

## What I could not resolve
- The phrases quoted in my task are not verbatim in the seven comments. "All four corners of that observed example exist" is in the body of issue #40, not in comment 8178796303, so I added that passage as `mc-02-brief`, and the instrument's own description (8185933335) as `mc-03-instrument`. With the corpus reading `mc-10-current` the collection has ten items, three more than the seven sources.
- Six names from the comments and their linked files do not resolve in the served corpus: `tol_helly_iff_of_minFail_eq`, `tol_helly_iff_of_failure`, `unique_failure_of_sum_eq`, `tol_unique_pair`, `crit_partition_of_sum_eq`, `minFail_iff_every_choice_covers`. `existing` found no successor and I name none. Details in `declaration_status.json`.
- 40 / 11 / 29 was not recounted on the served edition: that needs the `exchange` instrument, which is not a read tool. The sources do not say which 11 places are filled, nor judge the other 28 vacancies.
- I ran no Lean. "Passes Lean" and "checked" are the authors' reports throughout.
- I found no signed final JC-3.4 return; `mc-09-adoption` is one lead's first draft.
- Two header ids appear for the Claude lead of JC-3.4 (`claude-34-01GVQmwy`, later `claude-34-lead`). I kept each as written. Issue #40's body is posted under login WillWhittakerDHP and the section I quote names Will; GitHub shows no finer authorship.
- The served corpus is at revision 6b56a26d, not at the Chalkboard pin f2b935f the task gave. The files quoted are the same at both (their last commits are earlier), and source links use 6b56a26d.

## Where I paraphrased instead of quoting, and why
- Everything in [square brackets] is mine. It is longest in `mc-10-current` and `uf-06-status`, which report tool readings: the tools answer in JSON (which names resolve, which areas gained declarations, what the release build holds), so there are no sentences to quote. Byte-identity of the two source trees is from `diff` on the local checkouts.
- Statements marked "as the server prints" were copied by hand from tool replies, with leading universe and implicit binders cut at "…". They are the only quotations not machine-checked. All others are checked as substrings of the fetched sources by `_build/build_packets.py`.
- Markdown bold and block-quote markers are dropped inside quotations; table cells are joined with " | ".
- `mc-06-withdrawal`: the bracket says which sentence of 34-V15 is withdrawn. That is my inference from "All-zero centres also lose the failure".
- `mc-08-challenge`: the bracket brings in a later status line from another file (`Argument.md`), because the comment's own "Hand proof and finite checks so far" was overtaken.
- `mc-09-adoption`: the bracket reports, without quoting, that a later draft (8210032021) keeps the sentence on candidates and drops a "0 of 10 pairs" figure. I left that figure out of `mc-04-census` and `mc-09-adoption`, since its author withdrew it after the other lead asked what it measured.
- The learner's opening for the second collection is mine. So are both keys, the variants' replacement brackets, and the titles.

## Where the seven comments and the current corpus disagree, or sit uneasily
1. On adoption they agree: 34-R1 says the follow-on results are candidates, not adopted, and none of their names is in the served corpus. `setPFits_of_small_parts` is there, as 34-R1 says. It is not in release 1.1.0, whose research library is pinned to 28 December: "Adopted on main" is not "in the adopted release".
2. **The corpus already had an equality theorem.** `Cascade.MinimalFailure.minFail_card_eq_sum_iff` (`Fit/Attainment.lean`, only commit 25 December, also in release 1.1.0's research library) characterizes a minimal failure of size ∑ h p by its critical sets: pairwise disjoint, each of size h p, covering S. Read beside `Extremal.lean`, its forward direction states what `crit_partition_of_sum_eq` states. No comment on issue #40 mentions the theorem or the file, and neither lead's search surfaced it. I ran no Lean, so this is a reading, not a finding. It is the one place where the corpus may change the story, and worth a check with `existing` on the candidate files or `search_theorems match="related"`.
3. Within the seven: 34-R1 says "the support the structure predicted is the support of the proof"; 34-V15 says statement and body edges were traversed and "Proof edges were excluded". 34-R1 also says the "equality case" was proved, where 34-V16 had shown equality is not needed for that conclusion. The key lists both under (d).
4. 34-R1 gives "State at 01:20 UTC" and a footnote "Edited 01:18 UTC"; GitHub records creation at 01:16:12 and last update at 01:16:50. I used GitHub's times.
5. The census is reported on two graphs (references digest b9ddcea7…; served 7a50bfc, graph 89f0d64c…) with the same counts. Neither is the edition served now.

## Files (sha256)
- `missing_corner_packet.json` 522d478971235b856c4308c6a965571f72b1c3bed70411fb5cf2777bb6574f12 (10 items, 1883 words of text)
- `missing_corner_key.md` 05978555ed676dfa80847d1eca08a4b44ff7c83ad60e53ad824d6bc61245c4d5
- `adverse_variants.json` 22d3ed17b1f41f517ae91e3c74f9b90fa43a3f6ab1b6478c04f3466556eb138f (HIDE, REVERSE, STALE, and two optional stricter forms)
- `unfamiliar_packet.json` 1479336770604a8a1a7101a339605c012d411b5ed5384ad80bc454aab334d14d (6 items, 1250 words of text)
- `unfamiliar_key.md` 47088dca00990a7ead800372285a63e1e97a077bbc067830dfed3f506d870c12
- `declaration_status.json` c4190d24c7f91d62f72e207dd0be559227ca4cf63d0a167dba3af49640856173 (not asked for: the per-declaration table, machine-readable)
- `_build/build_packets.py` 3cb3ec15e86ab1a7e79998650fdea84bbfa481b445e4766f9fdf0603f8cec8ec; `_build/build_variants.py` c4622521222eddd5dfce30b9386b01561ad7e37aaffe1293a6ced578b1aa6862
- `_raw/` is the fetch cache the build scripts check against. This file's own hash is in my report, not here.
