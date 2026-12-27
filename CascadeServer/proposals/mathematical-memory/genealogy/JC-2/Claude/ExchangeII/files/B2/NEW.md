# Three consequences

**1.** Let X be a finite set with a distance, and let some operations on X never increase the distance between two points. Each operation, applied to a point, also gives a report. Fix ε ≥ 0. Suppose that for every two points there is a finite sequence of operations after which either the two sequences of reports differ or the two resulting points are within ε of each other. Then there is one sequence, of length at most |X|⁴, such that any two points giving the same reports under it end within ε of each other.

**2.** Let finitely many points be moved among themselves by operations that each give a report. Each point has some acceptable labels. Suppose no operation destroys a shared label: if a set of points has a label acceptable to all of them, so has its image. Suppose also that a set of points has a shared label as soon as each of its subsets of at most k points has one. Then these are equivalent: (a) one sequence of operations has the following effect: whichever starting points gave the same series of reports, the points they have become share an acceptable label; (b) for every set of at most k starting points some sequence, which may depend on the set, does this for the starting points in that set.

**3.** Finitely many harmless tests may be applied, as often as wished, to an unknown case. A set of cases is given, together with a set G of grounds, each of which rules out some of the cases, and a relation saying which responses are acceptable in which cases (at least one response exists). Then an acceptable response can still be found after the loss of any m grounds iff the following holds. For every nonempty set of cases that all the tests treat alike and that has no response acceptable in all its members, more than m of the grounds in G rule out some member.

---

## Lean names, status, and search

| | Lean (`B2New.lean`) | status |
|---|---|---|
| 1 | `Rival.gather` | proved; axioms `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `Rival.gather_labels` | proved; same axioms |
| 3 | `Rival.survives` | proved; same axioms |

I searched the corpus copy by text only, not by statement shape.

1. No file mentions a distance-nonincreasing map in the forms tried. The special case where "within ε" is equality of a value for ever is the sample theorem `exists_lasting_partIssue_iff_pairs`. The argument is the familiar one for synchronizing words, so I expect the report-free case to be known outside the corpus.
2. The corpus has many results on witnesses of bounded size, but I read none of their statements. I listed the files that use its word for bounded witnesses and did not find one that by its title concerns tests that alter their subject. This is weak evidence of novelty.
3. The case with grounds only is close to `Cascade.Support.Additivity.established_iff_survives` and its neighbours. I did not find the form that combines grounds, tests and several acceptable responses.

A fourth candidate, always reaching an acceptable response or a list of at most k cases (`Rival.short_list`), was dropped: the corpus has it as `Cascade.Settling.residue_le_iff_of_card_le`.
