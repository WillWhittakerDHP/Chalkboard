**How much advance information can a year of testing replace?**

A reporter sees the true state and sends a short message. An investigator then chooses tests, sees their results, and must be ready for any question asked afterward. How many bits per case does the reporter need when the investigator can distribute a test budget across many cases?

Take finite states \(X\), questions \(Q\), acceptable answers \(A(x,q)\), and deterministic tests \(t:X\to Y_t\) of unit cost. A leaf carries a complete answer sheet. A tree \(T\) succeeds at \(x\) if its sheet answers every question acceptably. Write \(d_T(x)\) for the path length. A change of representation maps states forward, pulls questions and tests back, and translates acceptable answers forward. Require test simulation at no greater cost. Such maps compose and transport protocols.

For \(n\) cases let \(M_n(b)\) be the smallest menu of protocols covering \(X^n\), each spending at most \(\lfloor nb\rfloor\) tests. Each test addresses one case, but its choice may depend on every previous result. The reporter sends a menu index. Concatenation gives submultiplicativity.

**First step.** Even arbitrary interleaving obeys a one-case bound. For a nonnegative state weight \(w\) and \(0<z\le1\), set
\[
F(w)=\max_T\sum_{x:T\text{ succeeds at }x} w(x)z^{d_T(x)}.
\]
Stopping gives the largest weight covered by one sheet. Testing gives \(z\sum_y F(w\,1_{t=y})\). Take the larger of stopping and all testing options.

For product weights, the corresponding many-case value is exactly \(\prod_i F(w_i)\). Separate trees attain it. For the reverse inequality induct on remaining tree depth. Stopping satisfies the bound because a sheet tuple covers a rectangle. Testing case \(j\) leaves every other factor unchanged, and summing the child bounds replaces factor \(j\) by at most \(F(w_j)\). Thus for every probability \(p\),
\[
M_n(b)\ge z^{\lfloor nb\rfloor}F(p)^{-n}.
\]

**Prediction.** The best such bound gives the exact limiting bits per case. Test this first on three states with sheets covering any pair and one test distinguishing a singleton from the other two. The prediction is \((1-b)_+\log_2(3/2)\), attainable by testing fixed coordinates and covering the rest with random pair sheets.

**Next problem.** Prove equality in general. For each empirical state distribution \(p\), minimize \(I(X;T)\) over conditional tree choices supported on successful pairs with mean depth at most \(b\). Cover that class by sequences of trees of prescribed joint frequencies, truncating over-budget executions. Show that maximizing this minimum over \(p\) gives the optimized bound. Resolve integer rounding at the least feasible budget separately.

**Second development.** Weaken deterministic tests to sets of possible reports, requiring success under every permitted sequence. Use the deterministic formula to bound the rate over all fixed resolutions of ambiguity. Can an adversary who chooses reports after seeing the test history force a strictly larger rate? The obstruction is that distinct branches can now contain the same state. Their successful sets must agree on what the protocol guarantees there, and summing branch weights loses that information.
