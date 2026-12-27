import Mathlib
import Form.Identity
import Form.LeafClaimWitness

set_option autoImplicit false

namespace Task

open _root_.Form _root_.Form.LeafClaim

theorem goal {E : List Edge} {L : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) {k a b : ℕ}
    (w : Walk E k a b) (ha : a ∈ L) : ∃ S ⊆ L, S.length ≤ k + 1 ∧ a ∈ S ∧
      ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a =>
    exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he _ ih =>
    obtain ⟨S, hS, hl, hm, hw⟩ := ih (hE _ he).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, hS⟩, by simp; omega, List.mem_cons_self, fun E' h => ?_⟩
    refine .cons (h _ he List.mem_cons_self (List.mem_cons_of_mem _ hm)) (hw E' fun e hee h1 h2 => ?_)
    exact h e hee (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)

end Task

#print axioms Task.goal
