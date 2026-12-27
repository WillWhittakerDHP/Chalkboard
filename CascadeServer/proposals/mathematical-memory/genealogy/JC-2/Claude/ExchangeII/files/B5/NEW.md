# Three consequences

I looked in the corpus for each. How I searched is said under each one.

## 1

A machine has `n` possible states and some buttons. Pressing a button shows a reading and may change the state; both depend only on the state and the button. You are also given a function of the state, the answer. Suppose that for every two states there is a sequence of presses after which either the two readings recorded differ, or the two machines give the same answer now and after any further presses. Then one single sequence of at most `(n - 1) n²` presses has this property for all pairs of states at once.

- Lean: `B5.exists_list_cubic` (file `B5Acting.lean`), for a finite set of states that the buttons do not leave. Proved, no `sorry`, standard axioms.
- Corpus: it has the statement with `n⁴`. For machines that show nothing it has the cube `n³` when the states themselves must become equal, and `n⁴` when only the answers must. I read both modules and searched for "cube" and "synchroniz". I did not find the cube with readings, or for answers.
- Without readings, and for equality of states, cubic bounds of this kind are classical and better constants are known.

## 2

A finite list of `k` tests is given, and at least one possible answer; a test does not alter what it is applied to. Each day some of them are on offer, never none, and you may do one. Each test is on offer at least once in any `W + 1` consecutive days. If some procedure with all the tests always at hand, however long, always ends with an acceptable answer, then you can be sure of an acceptable answer after `k (W + 1)` days. The bound does not depend on the length of the procedure.

- Lean: `B5.dated_of_settled` (file `B5New.lean`). Proved, no `sorry`, standard axioms.
- Corpus: it has the bound `m (W + 1)` for a procedure of `m` tests, and separately the fact that `k` tests are enough when all are at hand. I searched for other uses of its definition of settling under a timetable and did not find the combination. It is a short corollary.

## 3

Take a finite number of yes/no variables, a rational-valued function `q` of them, and any family, possibly infinite, of groups of the variables. Consider nonnegative weights on the joint values. The total of `q` against a weight is determined by the weight's marginals on the groups exactly when each set of variables whose alternating coefficient in `q` is nonzero lies inside one of the groups. (The coefficient at `T` is the signed sum of `q` over the points whose set of "yes" variables lies in `T`.)

- Lean: `B5.marginals_fix_iff` (file `B5Cube.lean`). Proved, no `sorry`, standard axioms.
- Corpus: it has this for functions `q` with values yes or no and a finite family of groups, and a general criterion by linear functionals for arbitrary linear readings. I searched its folder on records for a version with rational-valued `q` and did not find one. The extension is routine; I do not claim that it is new to mathematics.
