import CascadeMemory.Support.Transversals.SupportEnumeration
/-! Found by the run over pairs of open statements: one open statement gives another. -/
set_option autoImplicit false
theorem poly_le_quasi (p : Polynomial ℕ) : ∃ c, ∀ k, p.eval k ≤ 2 ^ (c * (Nat.log 2 k + 1) ^ 2) := by
  refine ⟨p.eval 1 + p.natDegree, fun k => ?_⟩
  set L := Nat.log 2 k + 1 with hL
  have hk : k ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) k).le
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : p.eval k ≤ p.eval 1 * (2 ^ L) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hk i).trans
      (Nat.pow_le_pow_right h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  refine h2.trans ((Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ?_)
  rw [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have : 1 ≤ L := by omega
  nlinarith [Nat.zero_le (p.eval 1), Nat.zero_le p.natDegree, Nat.mul_le_mul_left (p.eval 1) (Nat.one_le_pow 2 L this),
    Nat.mul_le_mul_left p.natDegree (Nat.le_self_pow two_ne_zero L)]
open Cascade.Support.Transversals in
theorem quasi_of_polynomial : next_support_polynomial.statement → next_support_quasipolynomial.statement := by
  rintro ⟨f, ⟨M⟩, hf⟩
  obtain ⟨c, hc⟩ := poly_le_quasi M.time
  exact ⟨f, c, M.toTM2ComputableInTime, hc, hf⟩
#print axioms quasi_of_polynomial
