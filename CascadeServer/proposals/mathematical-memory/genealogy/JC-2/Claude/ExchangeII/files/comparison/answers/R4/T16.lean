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
  refine Support.Separation.gluable_fix (I.allVars2 q) I.gdom cs P σ hσ.bool (allVars2_cover I q)
    (fun c hc _ => hm c hc) ?_ .ans hP hσ.ans hout
  intro c hc
  by_cases ht : isTT c = true
  · have : c.vars = [] := by
      obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hc
      revert ht
      generalize fixG σ c0 = g
      cases g <;> simp [isTT, G.vars]
    exact Or.inl (by simp [this])
  · exact hsep c (List.mem_filter.mpr ⟨hc, by simpa using ht⟩)

end Task

#print axioms Task.goal
