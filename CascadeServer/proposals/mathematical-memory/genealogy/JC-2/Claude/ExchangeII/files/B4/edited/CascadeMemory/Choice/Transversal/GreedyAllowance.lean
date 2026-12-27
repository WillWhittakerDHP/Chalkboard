import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The allowance of a greedy cover -/

set_option autoImplicit false
namespace Cascade.Choice.Transversal

/-- The allowance for `n` items when `b` sets cover them. -/
noncomputable def allowance (b n : ℕ) : ℝ := if n < b then n else b * (1 + Real.log (n / b))

/-- Removing a share of at least `1 / b` uses at least one unit of allowance. -/
theorem greedy_step {b m c : ℕ} (hc : 0 < c) (h : m + c ≤ b * c) : allowance b m + 1 ≤ allowance b (m + c) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold allowance
  by_cases h1 : m + c < b
  · rw [ite_eq_left (by omega), ite_eq_left h1]; push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  rw [ite_eq_right h1]
  have hlog : 0 ≤ Real.log ((m + c : ℕ) / b) :=
    Real.log_nonneg ((one_le_div hb').2 (by exact_mod_cast not_lt.1 h1))
  by_cases h2 : m < b
  · rw [ite_eq_left h2]
    have : (m : ℝ) + 1 ≤ b := by exact_mod_cast h2
    nlinarith
  · rw [ite_eq_right h2]
    have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hn : (0 : ℝ) < (m + c : ℕ) := by push_cast; positivity
    have h3 : 1 - (m : ℝ) / (m + c : ℕ) ≤ Real.log ((m + c : ℕ) / m) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hn hm)
      rwa [inv_div] at this
    have h4 : Real.log ((m + c : ℕ) / b) - Real.log (m / b) = Real.log ((m + c : ℕ) / m) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    have h5 : 1 ≤ b * (1 - (m : ℝ) / (m + c : ℕ)) := by
      rw [one_sub_div hn.ne', ← mul_div_assoc, le_div_iff₀ hn]; push_cast
      have : ((m + c : ℕ) : ℝ) ≤ b * c := by exact_mod_cast h
      push_cast at this; linarith
    nlinarith

theorem allowance_nonneg (b n : ℕ) : 0 ≤ allowance b n := by
  unfold allowance
  split_ifs with h
  · positivity
  · obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    · have : 0 ≤ Real.log ((n : ℝ) / b) :=
        Real.log_nonneg ((one_le_div (by exact_mod_cast hb)).2 (by exact_mod_cast not_lt.1 h))
      positivity

theorem allowance_le (b n : ℕ) : allowance b n ≤ (1 + Real.log n) * b := by
  unfold allowance
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · split_ifs <;> simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.log_nonneg hn'
  split_ifs with h
  · have : (n : ℝ) ≤ b := by exact_mod_cast h.le
    nlinarith
  · obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [Real.log_div (by positivity) (by positivity)]
    have := Real.log_nonneg hb'
    nlinarith

end Cascade.Choice.Transversal
