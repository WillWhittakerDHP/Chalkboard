import CascadeMemory.Support.Separation.Gluing

set_option autoImplicit false

namespace Task

open Cascade _root_.Inquiry

theorem goal (I : Input) (q : Question) :
    let cs := I.constraintsG2 q
    let σ := (certifiedFixing cs).1
    let P := partOf (reduceG σ cs)
    Support.Separation.ReducedOutsideSat (I.allVars2 q) I.gdom cs P σ →
    Support.Separation.Gluable (Support.Separation.base (I.allVars2 q) I.gdom) Support.Separation.prem
      (Support.Separation.qv .ans) (Support.Separation.cat cs) (Support.Separation.insFix P σ) := by
  intro cs σ P hout
  obtain ⟨hσ, hm⟩ := certifiedFixing_ok I cs
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG σ cs)
  refine Support.Separation.gluable_fix (I.allVars2 q) I.gdom cs P σ hσ.1 (allVars2_cover I q)
    (fun c hc _ => hm c hc) ?_ .ans hP (certifiedFixing_ans cs) hout
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  by_cases ht : isTT (fixG σ c0) = true
  · left
    intro u hu
    cases h : fixG σ c0 <;> rw [h] at ht hu <;> simp [isTT, G.vars] at ht hu
  · exact hsep _ (List.mem_filter.2 ⟨List.mem_map_of_mem hc0, by simpa using ht⟩)

end Task
#print axioms Task.goal
