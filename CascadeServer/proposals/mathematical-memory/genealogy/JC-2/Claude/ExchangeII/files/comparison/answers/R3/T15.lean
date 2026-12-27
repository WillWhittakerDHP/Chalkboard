import Mathlib

set_option autoImplicit false

namespace Task

theorem goal (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cons a h ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a.1 + 1), fun m hm p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · have := le_of_max_le_right hm; omega
    · exact hN m (le_of_max_le_left hm) p hp

end Task
