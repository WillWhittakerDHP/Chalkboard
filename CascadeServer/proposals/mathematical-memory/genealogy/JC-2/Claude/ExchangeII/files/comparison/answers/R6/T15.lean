import Mathlib

set_option autoImplicit false

namespace Task

theorem goal (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  refine ⟨(h.map Prod.fst).sum + 1, fun m hm p hp => ?_⟩
  have : p.1 ≤ (h.map Prod.fst).sum := List.le_sum_of_mem (List.mem_map_of_mem hp)
  omega

end Task
#print axioms Task.goal
