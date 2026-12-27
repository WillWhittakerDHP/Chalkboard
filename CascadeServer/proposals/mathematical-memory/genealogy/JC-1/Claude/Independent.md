# JC-1 · Claude's independent report on Waves I–III

27 December 2026. For Will. **Not for the other team until both reports are fixed**: it contains worked answers.

## 1. The answer

**Can the way bodies of mathematics grow together help us discover mathematics we would otherwise miss?** Not in the form we started with. A narrower form survived, and some of what it turned up is good mathematics.

- **An ancestry of subjects failed every test we gave it.** Neither of the two readers who weren't told the hypothesis found a common root or a tree. Return counts are not evidence. Of 18 dependency links that were a theorem's only tie to another development, 9 were incidental or subject-free.
- **What survives is a question to ask, not a family tree.** Take two ways of examining the same object. After the second, does the first have anything new to say? There is an exact test for this, proved in Lean.
- **The strongest rival is just as credible.** Results transfer when an exact condition is met, whatever subject they come from.
- **The most productive habit was to interrogate a finished result:** what is it *not* saying? Several of the best results came that way. Working from the ancestry did produce two things: the test above, and a theory of which questions survive losing evidence. Both use standard mathematics.
- **For Chalkboard,** the leading change is small: keep one accountable lead, and spend fresh minds just after an answer is proved. A one-page list of pointed questions might do as well, so that has to be tested first.

None of this shows that any method works better than another. These waves produce predictions and designs, not comparisons.

## 2. What the genealogy became

| Version | Verdict | Deciding evidence |
|---|---|---|
| Subjects descend from subjects, from distinction up to stress | Fails | Two blind recoveries. Belonging and alternatives are exceptions to each other in both directions. "Organization" dissolved into several subjects |
| Returns between subjects show joint growth | Fails as a measure | The same 348 returns look low, ordinary or high depending on the control. Two versions of one described control disagree in sign |
| Dependencies record ancestry | Fails as a rule | The detour census (section 4) |
| Subjects are *passes* over a shared object | **Survives, proved** | One ordered pass is enough exactly when reversing the order never gives more. Otherwise you must go back, and no fixed number of returns suffices for every system |
| One subject creates the *questions* another answers | **Open, promising** | Some lemmas are stated wholly in one subject, yet only a question from another uses them |

**The rival.** A cross-subject result divides into a portable theorem, a condition, and a reason the condition holds here. Tested on the case thought most likely to refute it, this gave a new theorem (section 3, item 2). It does not explain who thought to ask.

**Where they disagree:** the genealogy says a related partner is the best place to look. The rival says a partner with a matching condition is.

## 3. The strongest discoveries

I re-ran the Lean for items 1–5 myself against the actual corpus: no `sorry`, standard axioms only. "New" means we did not find it in the corpus by searching, which is weaker than proof of absence.

1. **The future and the question are one notion.** Two stocks behave alike under every loss and gain exactly when the places where they agree settle the question. It needs no hypotheses on the observation, joins Withdrawal to Support, and generalizes `fut_restrictOrAdd_iff`. The clue was an ordinary-looking fragment repeated inside two proofs. The general proof is *longer*, so ranking by size saved would have hidden it.
2. **When must you ask the very question?** Exactly when it does not follow from finitely many strictly weaker ones. For an unknown subgroup, you must ask about an element, or another generator of the same cyclic subgroup, exactly when its order is a prime power above 1. The mathematics is elementary. The link to inquiry looks new.
3. **"Five findings suffice", stated for real organizations.**
   - The corpus proof builds an organization and discards it, because the theorem only speaks about tables.
   - Noticing that led to the stronger statement about actual organizations: five suffice and are needed.
   - The smallest unexplainable list has at most three findings or exactly five, never four.
4. **A promise can destroy the best record.** If callers promise to remove only things that are present, then from three items on there may be no single least sufficient record. Counting is still the *smallest*. The phenomenon is known for incompletely specified machines. The exact threshold and the counting result appear new here.
5. **A better bound in the State development.** `exists_forgetting_class_iff` holds with the cube of the number of states instead of the fourth power. The weaker bound came from borrowing a theorem from Inquiry. Help from another subject made the result worse.
6. **A practical gap in the adopted `Form.Pres.ask`.** It can answer "unsupported" where every completion answers yes. Reordering two checks would fix that soundly. The investigator verified this; I did not re-run it.

**Most consequential:** item 1 as mathematics, item 3 as method.

## 4. The seven emphases

1. **Five inheritances.** Conceptual, structural and propositional inheritance move together. Whether proof methods follow a separate map is **unresolved**: the detector was right about one time in four, which alone would produce the weak link we saw. Question-inheritance does come apart from the rest.
2. **Intervention and reinvention.**
   - 27 links were drawn by rule and all but one client was re-proved without its supplier. In 14 the supplier was incidental or subject-free. In 13 it carried real content.
   - An accident was informative. Readers predicting the next edition partly re-derived three results I had withheld (Farkas, Harris, linear readings), against one real forecast. All three are textbook results.
3. **The discovery process.** The usual ladder (access, recognize, compose, invent) lacks a rung: **nobody asked**. An ignored lead, a rejected lead and an unseen lead currently leave the same trace, so the largest loss cannot be located from present records.
4. **Isolation.** Subagents here do not inherit the commission, but they can reach everything: masked at best. A client with no tools is genuinely isolated and costs about 10 cents a reading. Identical readers barely vary, so the sample size is the number of mathematical cases, not readers.
5. **Editions.**
   - Refactoring proofs preserves which surviving results rest on which. It changes return counts and bottlenecks. Merging equivalents can erase rival roots.
   - Forecasting a real successor (638 additions) gave one success in about 41 distinct bets. It came from two finished results nobody had joined.
   - Copying the open-statement list scored 0 of 15. That list is what earlier work could not settle, so it measures difficulty, not direction.
6. **Evidence standards.** See section 5.
7. **Mathematical and empirical obligations.** The traffic ran both ways on synthetic cases. Decomposing a proof exposed two untested conditions that made published "passing" implementations fail. The analogy breaks on silence: Lean reports a missing hypothesis, while a trial says nothing unless some case needs it.

## 5. Instruments

| Instrument | Finding |
|---|---|
| Whole corpus | Rebuilt independently: 2,418 of 2,418 modules, exact dependencies |
| `intervene.py` | Reproduces CE-46's digest. Labels a broken theorem "unstatable" when its statement contains `let` |
| `dependencies.py` | Reads an approximate graph. For adopted results it sees 46% of proof uses, and 187 of 1,977 "unused" verdicts are wrong. The exact graph sits in the same edition |
| `room.py` | Catches names and exact copies. All 13 leaks of *meaning* passed |
| `related`, `shape` | Miss 95–100% of truly related pairs. An empty answer means almost nothing |
| Recovery checks | One forged recovery passes all of them. A small normalizer catches it |
| `premises.py vary` | No longer proves falsehoods. "Open" is weak: it missed the counterexample 6 |

A proposed better search, ranking by shared rare dependencies, looked good on 58 pairs, then failed on independent ones: four of six share nothing to rank. Unfolding definitions first is a modest improvement.

## 6. The proposed investigation

**Answer, then turn.** It stands whether or not any ancestry is real.

1. **Open** with your question in your words. Check for an existing answer. If the wording is in doubt, a second mind formulates it before seeing the lead's view.
2. **Pursue** with one lead. At a stall, write the exact missing statement.
3. **Turn.** Once something is proved, two fresh minds each get the bare statement and one question: *Exactly when? What next? Without the names? Together with what?* To these I would add: *what is it not saying?*
4. **Filter after the turn, not before.** Judging worth in advance would have refused the question that linked two modules.
5. **Pay.** Offer each new theorem to the open statements.
6. **Hand on** definitions, theorems, separating examples, open statements and tested ranges. No story.

You see one explanation and at most one new question.

**The strongest replacement for the commission itself:** two differently founded theories grow on the same ground. Newcomers solving new problems with them decide which is developed. It has no judge if theories do not help newcomers, so that needs a cheap test first.

**The Atlas** should not open an investigation. It should answer one query, "what else does this job?", and distinguish *used by*, *proved equal* and *proved different*.

## 7. Two separate judgements

**Routine yield: low.**
- 0 of 40 blind-graded repeated-reasoning leads were hidden conceptual links; 8 were modest laws worth stating.
- One edition forecast succeeded in about 41 distinct bets.
- Three of the ten most unusual returns were genuine on reading, before any attempt to re-prove them without the detour.

**Best consequential discovery: real, but not a breakthrough.** Items 1 and 3 join developments and strengthen existing results. Remove the best case and several verified improvements remain. I can't say the genealogy caused them. Most came from an agent with full access pressing on one particular result.

**Cost:** 47 investigators, about 9.9 million tokens including a 4-agent context check, 30 isolated readings ($2.98), and roughly an hour and a half.

## 8. My own predictions, frozen before dispatch

| Prediction | Outcome |
|---|---|
| A single genealogy fails blind recovery; Inquiry and Organization are recovered | Half right. It failed, but Organization dissolved too |
| Statement and proof ancestry rank differently | Not supported, or unresolved |
| Returns do not exceed rewiring | Void. The control was nearly circular |
| The best yield is an instrument by-product | Supported, in my judgement |
| Under 1 in 10 "proved inside" leads expose a law | Consistent: 0 of 20, too few to be sure |
| Open obligations predict better than neighbours | **Wrong** on this test: 0 against 1 |
| The largest loss is between delivered and tried | Untested. I had missed "nobody asked" |
| Applications generate mathematics; the reverse is weaker | Half right. The reverse was stronger than I expected |

## 9. Predictions frozen for the exchange

1. A page of questions gives at least two thirds of the gain from fresh minds. *Refuted below one third.*
2. A genealogy brief beats an equally long false one by less than 15 points. *Refuted at 15 or more.*
3. In a fresh draw, at least 40% of sole links between developments are idle. *Refuted below 20%.*
4. Idle links lead to stronger theorems at least twice as often as links that carry content. *Refuted at parity.*
5. Where separate study fails, at least 85% of natural pairs need exactly two rounds. *Refuted if over 25% need three.*
6. Related partners do not beat partners matched by condition. *Refuted by a 10-point lead.*
7. At least 40% of lemmas used only by another subject are substantive. That would support an ancestry of questions. *Refuted below 15%.*
8. Withheld textbook results are reinvented at least three times as often as results native to the corpus. *Refuted at parity.*

## 10. What to run next

1. **Is the page enough?** Sixty theorems, five arms, about $132 in readings plus grading. It decides most of section 6.
2. **Which partners yield joint results:** kin, matched or random? About $144.
3. **What should a successor inherit?** About $32.
4. **Do idle links mark theorems stated below their meaning?** About $72.
5. **Confirmation on the reserved families,** only if something earlier wins.

I recommend starting with the first. The six-family A/B/C/D pilot is designed but shows only very large effects, so it should not decide adoption. The full designs, with power calculations, are in the evidence archive (`frozen/closing/design-design.md`).

## 11. Decisions

| | Item | Why |
|---|---|---|
| **Keep** | One accountable lead; Lean as the only warrant; blind criticism; no narrative archive | Nothing here replaces them |
| **Change** | An existing answer triggers a turn before closing | The commonest miss may lie one question past the answer |
| **Change** | Never read "nothing found" or "unused" as evidence without the exact graph | Section 5 |
| **Replace** | Return counts and raw ancestry as evidence → try to re-prove without the link | Section 4 |
| **Investigate** | The page of questions; rival theories; ancestry of questions | They decide the design |
| **Defer** | Changes to roles, phases, names or package layout based on ancestry | No support yet |

**For you, separately from the study:** whether to commission landing items 1–5 of section 3 and looking at item 6. I have changed nothing.

## 12. Limits, exposure and my mistakes

- **Shared blind spots.** Every investigator, grader and examiner is probably the same model. Their agreement is weak evidence.
- **I partly spent two reserved families.** I removed all seven from the predecessor edition but left them in the successor. The scorers opened files in Records and TreeFamily. Five remain clean: Causation, Inspection, JointIdentification, Ops and Reports. Small incidental exposures are listed in the individual accounts.
- **Reading exposure.** I read the hypothesis and engineering returns before dispatch, so I am informed. Waves I and II were masked, not isolated.
- **Boundary slips.** One investigator tried to list another's folder and one tried to list server directories. Both were refused, reported it and did not retry.
- **Missing material.** The original `ReadingUnion.lean`, the matcher's lists and the three Scheduler comparison rows could not be reproduced.
- **Novelty** was checked by search only. At least one claim of novelty was overturned that way.
- **Pins.** Corpus `7ca7ead0`, software `dd828b35`, Cascade 1.0.1 on Lean 4.36.0. `main` has since moved to `c3290ceb`.

The matched pilot and the exchange have not been started.
