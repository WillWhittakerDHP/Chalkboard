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
  intro goal'
  obtain ⟨F, S, ops, mx, h⟩ := solveBlock_none_done (fun _ => []) [] [] [.aux 0] (fun _ => true) (fun _ => false)
  have h1 := (goal' (by simp) h).1.2 ⟨fun _ => 0, by simp, by simp⟩
  unfold solveBlock at h
  have hn : nubFast [.aux 0] = [.aux 0] := by simp [nubFast]
  simp only [hn] at h
  split at h
  · rename_i hf
    have hp := posOK_of_fastOK (Bool.and_eq_true_iff.1 hf).1 (by simp [blockProblem])
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S h1
    obtain ⟨w, hw, -⟩ := ((run_spec hp h).2 s).1 hs
    simpa [blockProblem] using hw (.aux 0) (by simp [blockProblem])
  · rename_i hf
    refine hf ?_
    simp [fastOK, blockProblem, checkPos, posMap, annotate]

end Task
