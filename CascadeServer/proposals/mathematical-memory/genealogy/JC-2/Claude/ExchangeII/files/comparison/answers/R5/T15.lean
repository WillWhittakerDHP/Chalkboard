import Mathlib

set_option autoImplicit false

namespace Task

theorem goal (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  induction h with
  | nil => exact ⟨0, fun _ _ _ hp => by simp at hp⟩
  | cons a t ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a.1+1), fun m hm p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · exact hN m (le_trans (le_max_left _ _) hm) p hp

end Task
