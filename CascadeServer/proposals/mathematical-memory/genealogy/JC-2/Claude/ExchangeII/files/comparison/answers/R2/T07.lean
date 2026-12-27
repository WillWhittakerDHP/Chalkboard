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
  | nil a => exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he w ih =>
    obtain ⟨S, hS, hl, hm, h⟩ := ih (hE _ he).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, hS⟩, by simpa using hl, by simp, fun E' hE' => ?_⟩
    exact .cons (hE' _ he (by simp) (by simp [hm])) (h E' fun e h1 h2 h3 => hE' e h1 (by simp [h2]) (by simp [h3]))

end Task

#print axioms Task.goal
