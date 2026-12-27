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
  let u : GV := .aux 0
  obtain ⟨F, S, ops, mx, hrun⟩ :=
    solveBlock_none_done (fun _ => []) [] [] [u] (fun _ => true) (fun _ => false)
  have hS : S ≠ [] :=
    (@h (fun _ => []) [] [] [u] (fun _ => true) (fun _ => false) none (by simp) F S ops mx hrun).1.2
      ⟨fun _ => 0, fun v hv => by simp at hv, fun c hc => by simp at hc⟩
  have e1 : nubFast [u] = [u] := by simp [nubFast]
  unfold solveBlock at hrun
  simp only [e1] at hrun
  have hf : fastOK (blockProblem (fun _ => []) [] [u] (fun _ => false)) []
      (fun v => (posMap [u]).getD v 0)
      (fun v => (lastMap ((blockProblem (fun _ => []) [] [u] (fun _ => false)).annotate
        (fun v => (posMap [u]).getD v 0))).getD v 0) = true := by
    simp [fastOK, blockProblem, Problem.annotate, checkPos, posMap]
  rw [ite_eq_left (by rw [hf]; rfl)] at hrun
  have hp := posOK_of_fastOK hf (by simp [blockProblem])
  obtain ⟨-, hmem⟩ := Problem.run_spec hp hrun
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
  obtain ⟨w, hw, -⟩ := (hmem s).1 hs
  have := hw u (by simp [blockProblem])
  simp [blockProblem] at this

end Task
