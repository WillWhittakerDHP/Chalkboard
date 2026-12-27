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
  refine Support.Separation.gluable_fix _ _ _ _ _ hσ.1 (allVars2_cover I q) (fun c hc _ => hm c hc) ?_ .ans hP
    hσ.2 hout
  intro c hc
  by_cases ht : isTT c = true
  · left
    intro u hu
    cases c <;> simp_all [isTT, G.vars]
  · exact hsep c (List.mem_filter.2 ⟨hc, by simp [ht]⟩)

end Task
