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
  obtain ⟨F, S, ops, mx, hs⟩ := solveBlock_none_done (fun _ => []) [] [] [.ans] (fun _ => true) (fun _ => false)
  have hS : S = [] := by
    have h' := hs
    unfold solveBlock at h'
    have hn : nubFast [GV.ans] = [GV.ans] := by simp [nubFast]
    simp only [hn] at h'
    have hf : fastOK (blockProblem (fun _ => []) [] [GV.ans] (fun _ => false)) []
        (fun u => (posMap [GV.ans]).getD u 0)
        (fun u => (lastMap ((blockProblem (fun _ => []) [] [GV.ans] (fun _ => false)).annotate
          (fun u => (posMap [GV.ans]).getD u 0))).getD u 0) = true := by
      simp [fastOK, blockProblem, checkPos, posMap, Problem.annotate]
    rw [if_pos (by rw [hf]; rfl)] at h'
    have hp := posOK_of_fastOK hf (by simp [blockProblem])
    have hr := ((Problem.run_spec hp h').2)
    refine List.eq_nil_iff_forall_not_mem.2 fun t ht => ?_
    obtain ⟨w, hw, -⟩ := (hr t).1 ht
    have := hw .ans (by simp [blockProblem])
    simp [blockProblem] at this
  have := (@h (fun _ => []) [] [] [.ans] (fun _ => true) (fun _ => false) none (by simp) _ _ _ _ hs).1
  exact this.2 ⟨fun _ => 0, by simp, by simp⟩ hS

end Task
#print axioms Task.disproof
