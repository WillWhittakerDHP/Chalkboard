import Mathlib

set_option autoImplicit false

namespace Task

theorem goal (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  refine ⟨(h.map Prod.fst).sum + 1, fun m hm p hp e => ?_⟩
  have := List.single_le_sum (l := h.map Prod.fst) (by simp) p.1 (List.mem_map_of_mem hp)
  omega

end Task

#print axioms Task.goal
