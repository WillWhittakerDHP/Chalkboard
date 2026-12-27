import Mathlib

set_option autoImplicit false

namespace Task

theorem goal (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  induction h with
  | nil => exact ⟨0, fun _ _ p hp => by simp at hp⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a.1 + 1), fun m hm p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · exact hN m (by omega) p hp

end Task

#print axioms Task.goal
