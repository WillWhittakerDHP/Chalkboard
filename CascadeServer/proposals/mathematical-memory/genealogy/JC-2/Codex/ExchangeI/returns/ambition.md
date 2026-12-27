**Ambition.** Determine when choosing the next test in light of earlier reports buys a lasting advantage as reports become less trustworthy.

Take finite sets of worlds \(W\), answers \(A\), and repeatable tests \(T\). Each world \(w\) accepts a nonempty subset \(A_w\subseteq A\). Each test \(t\) has a finite report alphabet \(R_t\) and a relation specifying which reports are truthful in each world. A history maps to the worlds in which at most \(k\) reports were untruthful. A policy maps histories to tests or final answers. It may stop precisely when the surviving worlds share an acceptable answer. Concatenation adds discrepancy counts. Increasing \(k\) enlarges the surviving set and shrinks the set of safe answers.

**First obstruction.** Suppose every proper subset of \(W\) shares an answer, but \(W\) itself does not. Then the inquiry ends as soon as any world is eliminated. For each test define

\[
p_t=\max\left\{\sum_{r\in R_t}x_r:
x_r\ge0,\quad \sum_{r\text{ untruthful in }w}x_r\le1
\quad(w\in W)\right\}.
\]

Assume \(p=\min_t p_t<\infty\). Both adaptive and predetermined worst-case test counts equal \(kp+O(1)\) as \(k\) grows.

For the upper bound, repeat a minimizing test. A transcript surviving in every world gives a feasible packing after dividing report counts by \(k\), so \(\lfloor kp\rfloor+1\) tests suffice.

For the lower bound, each test has a distribution on reports with untruthfulness probability at most \(1/p\) in every world, by normalizing a rational optimal packing. For an infinite optimum use a universally truthful report. Cycle through a finite period realizing each distribution, keeping a separate counter per test. Regardless of the policy, after \(n\) tests every world has accumulated at most \(n/p+C\) discrepancies, where \(C\) is the sum of period lengths. This proves the claim.

**A finite advantage survives.** Arrange four worlds in two rows of two. Answer \(i\) is acceptable everywhere except world \(i\). Describe reports by the worlds in which they are untruthful. Test \(D\) reports either entire row. Test \(B\) reports either singleton in the upper row, and \(C\) either singleton in the lower row. With \(k=1\), ask \(D\), then ask the singleton test for the reported row. Some world incurs two discrepancies. Every predetermined pair admits disjoint reports, so three tests are necessary and sufficient.

**Weakening and prediction.** Allow several minimal groups of worlds lacking a common answer. I predict the adaptive advantage can then grow linearly with \(k\). The resistance is that a report can eliminate one obstruction while leaving another intact. A first test would use two groups requiring different local tests and a shared test revealing which group remains relevant. Compare the asymptotic costs of learning the group first and budgeting both local tests in advance.
