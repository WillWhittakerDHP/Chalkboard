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
  intro H
  obtain ⟨F, S, ops, mx, h⟩ := solveBlock_none_done (fun _ => []) [] [] [.aux 0] (fun _ => true) (fun _ => false)
  have h1 := (H (by simp) h).1.2 ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S h1
  have hmem : GV.aux 0 ∈ nubFast [.aux 0] := by simp [nubFast]
  unfold solveBlock at h
  simp only at h
  split at h
  · rename_i hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨-, hS⟩ := run_spec (posOK_of_fastOK hf.1 (by simp [blockProblem])) h
    obtain ⟨w, hw, -⟩ := (hS s).1 hs
    have := hw (.aux 0) hmem
    simp [blockProblem] at this
  · rename_i hf
    refine hf ?_
    simp [fastOK, blockProblem, nubFast, posMap, checkPos, Problem.annotate]

end Task

#print axioms Task.disproof
