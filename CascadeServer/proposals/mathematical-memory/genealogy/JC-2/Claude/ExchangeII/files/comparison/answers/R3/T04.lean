import CascadeMemory.Support.Separation.Gluing
import Organization.Supplier

set_option autoImplicit false

namespace Task

open Cascade G Frontier Frontier.Problem Reference _root_.Inquiry

theorem goal {dom : GV → List ℕ} {cs : List G} {need pref : List GV} {keep out : GV → Bool} {b : Option ℕ}
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ need) {F S ops mx}
    (h : solveBlock dom cs need pref keep out b = .done F S ops mx) :
    (S ≠ [] ↔ ∃ w, Sol need dom cs w) ∧ (out = (· == .ans) → .ans ∈ need → ∀ a : Ans,
      (possOf F S).has a = true ↔ ∃ w, Sol need dom cs w ∧ w .ans = a.code) := by sorry

theorem disproof : ¬ (type_of% @goal) := by
  intro h
  have hs : ∃ F ops mx, solveBlock (fun _ => []) [] [] [.ref 0] (fun _ => true) (fun _ => false) none =
      .done F [] ops mx := by
    have h1 : nubFast [GV.ref 0] = [GV.ref 0] := by simp [nubFast]
    have h2 : (posMap [GV.ref 0]).getD (GV.ref 0) 0 = 0 := by simp [posMap]
    unfold solveBlock
    simp only [h1]
    rw [ite_eq_left (by simp [fastOK, checkPos, blockProblem, Problem.annotate, h2])]
    simp [Problem.run, blockProblem, Problem.annotate, Problem.sortedAnnot, Problem.closedOK, Problem.loop]
    first | rfl | (simp [Problem.step, uniq, dedupAdj])
  obtain ⟨F, ops, mx, hs⟩ := hs
  exact (h (by simp) hs).1.2 ⟨fun _ => 0, by simp [Sol]⟩ rfl

end Task
