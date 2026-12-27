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
  let dom : GV → List ℕ := fun _ => []
  obtain ⟨F, S, ops, mx, hr⟩ := solveBlock_none_done dom [] [] [GV.ref 0] (fun _ => true) (fun _ => false)
  have key := hr
  have hn : nubFast [GV.ref 0] = [GV.ref 0] := by
    simp [nubFast]
  have hf : fastOK (blockProblem dom [] [GV.ref 0] (fun _ => false)) []
      (fun u => (posMap [GV.ref 0]).getD u 0)
      (fun u => (lastMap ((blockProblem dom [] [GV.ref 0] (fun _ => false)).annotate
        (fun u => (posMap [GV.ref 0]).getD u 0))).getD u 0) = true := by
    simp [fastOK, checkPos, posMap, blockProblem, Problem.annotate]
  unfold solveBlock at key
  simp only [hn] at key
  rw [if_pos (by rw [hf]; rfl)] at key
  have hp := posOK_of_fastOK hf (by simp [blockProblem])
  have spec := (Problem.run_spec hp key).2
  have hS : S = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro s hs
    obtain ⟨w, hw, _⟩ := (spec s).1 hs
    have := hw (GV.ref 0) (by simp [blockProblem])
    simp [blockProblem, dom] at this
  have g := (@h dom [] [] [GV.ref 0] (fun _ => true) (fun _ => false) none (by simp) F S ops mx hr).1
  exact g.2 ⟨fun _ => 0, by simp, by simp⟩ hS

#print axioms Task.disproof

end Task
