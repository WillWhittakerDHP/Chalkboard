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
    obtain ⟨S, h1, h2, h3, h4⟩ := ih (hE _ he).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, h1⟩, by simpa using h2, by simp, fun E' hE' => ?_⟩
    exact .cons (hE' _ he (by simp) (List.mem_cons_of_mem _ h3))
      (h4 E' fun e h h' h'' => hE' e h (List.mem_cons_of_mem _ h') (List.mem_cons_of_mem _ h''))

end Task
