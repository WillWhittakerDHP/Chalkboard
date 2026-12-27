# L0 · Questions as acceptance relations, with reductions as maps (lead, informed)

**Exposure.** The lead has read the JC-1 record, the full JC-2 brief including its candidate table and suggested rival, and the three exposed cases at the pin. Nothing here is an unprompted discovery.

**Primitive data.** A relation `R : S → A → Prop`: answer `a` is acceptable in situation `s`. No assertion, reference, test or information state is assumed. A state `Γ` is a set of situations.

**Settling, graded by what may be consulted.** `Via O R Γ`: some policy reading only `O` is acceptable throughout `Γ`. One answer for all is `O` constant; an answer in each situation is `O` the identity (some answer must exist).

**Maps.** `Red O R R' f`: send situations by `f`, translate answers back while consulting `O`. These compose, and what they consult accumulates.

**Main results (Lean, standard axioms)**
- `red_iff`: `f` carries settledness back on every state at once iff it is a reduction. So the maps are determined by settling and are not a further choice.
- `lasting`: for any `R` and any action, settling that survives every later act is settling of one joint question about all futures. It follows from transport (`settles_image`) and joint asking (`settles_all`). Questions, tests and plans are not needed. Choice of an answer per future is used.
- `reports_iff`: with several reports per situation or none, a policy exists iff each report's cell settles. Determinism of reports is not needed; an answer must exist for reports nobody gives.
- `consult_needed`: consulting cannot be removed.
- `withdrawal_not_from_open`: what remains open does not determine what remains open after a ground is withdrawn.

**Operations.** Conjunction: yes, `settles_all`. Restriction: yes, by smaller `Γ`. Sequence: yes for reductions, `Red.comp`. Alternatives: by disjoint answers, and settling a disjunction is not settling a disjunct. Iteration: only for a fixed horizon or a joint question over all futures; an adaptive loop that must halt needs well-founded trees, which this foundation does not supply.

**Generates.** Mention-some and partition issues, policies on observations, report schemas, lasting resolution, and transport of all of these along maps.
**Resists.** Cost and number of tests; computability of the policy; grounds, unless situations are taken to be ledgers.
**Fails when weakened.** Without a common answer type for the future, `lasting` still holds with a dependent type. Without choice, only its reverse half does.

**Cannot supply.** Withdrawal from `(Γ, R)` alone, by `withdrawal_not_from_open`. Taking ledgers as situations restores it, so grounds need more information, not clearly a separate beginning.

**Prediction, unexamined.** Outside clients that use lasting resolution never need the answers to be single-valued: each should replay for an arbitrary `R`. Refuted by a client whose proof needs functionality.

**Known mathematics.** Relations with these maps are close to Blass's category of questions and answers, Vojtáš's generalized Galois–Tukey connections and Weihrauch reductions. This was recalled, not looked up. The departure to test is grading by `O` together with actions on situations.

**Next problem.** Characterize the observations `O` for which `Via O R` survives an action, for non-functional `R`. For functions this is the usual future kernel; with overlapping answers there may be no coarsest `O`.
