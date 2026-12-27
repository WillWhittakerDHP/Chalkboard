# Three consequences

## 1
A machine has n states and some buttons; each button moves every state to a definite state. A light shows a function of the state. Suppose that for every two starting states there is a sequence of presses after which the light can never again distinguish them, whatever is pressed later. Then one sequence of at most (n − 1) · n(n − 1)/2 presses does this for all starting states at once: from then on the light behaves in the same way wherever the machine started.

- Lean: `B4.New.forget_cube` (from `B4.exists_reset_class`). Proved, no Cascade theorem used.
- Corpus: searched. It has this statement with the bound n⁴ (a sample theorem), and the bound n³ only for bringing the states themselves together. The case of states is standard outside the corpus.

## 2
A thing is in one of finitely many conditions, and has a fixed property that no experiment alters. An experiment may turn out in several ways, but its reading always shows which way it went. It can happen that someone who picks each experiment in the light of earlier readings always finds the property in at most three experiments, while every sequence of experiments fixed in advance, of any length, may leave it unknown. (If each experiment can turn out in only one way for each condition, this cannot happen.)

- Lean: `B4.chance_needs_choice` in `Prediction.lean`. Proved, no sample theorem used. The bound three is visible in `Chance.plan` and is not part of the statement. The parenthesis is the corpus theorem `Model.settlesPresent_tfae`.
- Corpus: searched by text for experiments with several outcomes. Found modules on readings with probabilities (`NoisyFirstTests`, `NoisyReadings`), and no such statement there. The search was by words, not exhaustive.

## 3
A question can be settled by at most n readings from a set U of instruments, whatever the case. Now instruments may be unavailable, and each reading and its result may make instruments available or unavailable. Suppose that, at every moment, any instrument of U can be made available after at most W further readings, by a suitable choice of what to read. Then n(W + 1) readings settle the question.

- Lean: `B4.New.wait_for_access` (from `B4.from_of_wait`). Proved, no Cascade theorem used.
- Corpus: searched the settling modules. It has the case of a timetable fixed in advance (a sample theorem), and not this one.
