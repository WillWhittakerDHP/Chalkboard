import CascadeMemory.MinimalFailure.Fit.Offsets

/-!
# Equality in the tolerance bound

An extremal minimal failure forces each hypothesis to need two rounds.
Even one hypothesis admitting a smaller witness would lower the sum.
-/
set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P : Type*} [DecidableEq ι] [Fintype P]

theorem tol_helly_iff_of_minFail_eq (d : ι → P → ℝ) {S : Finset ι}
    (h : MinFail (tolC d) S) (he : S.card = 2 * Fintype.card P) (p : P) (n : ℕ) :
    HellyWitness (tolC d) p n ↔ 2 ≤ n := by
  have two (q : P) : HellyWitness (tolC d) q 2 := by
    simpa using convex_helly (C := tolC d) (p := q) fun _ => convex_Icc _ _
  constructor
  · intro hw
    by_contra! lt
    have small : (∑ q, (crit (tolC d) q S).card) < ∑ _q : P, (2 : ℕ) :=
      sum_lt_sum (fun q _ => crit_card_le_of_helly (two q) S)
        ⟨p, mem_univ _, lt_of_le_of_lt (crit_card_le_of_helly hw S) lt⟩
    have bad := lt_of_le_of_lt (card_le_sum_crit h) small
    simpa [he, mul_comm] using bad
  · intro hn T fail
    obtain ⟨U, sub, bound, bad⟩ := two p T fail
    exact ⟨U, sub, bound.trans hn, bad⟩

end Cascade.MinimalFailure
