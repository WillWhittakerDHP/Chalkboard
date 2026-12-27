import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Support.Resolution.ObstructionCatalogue Cascade.Inquiry.RestrictionFutures

variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

def constAt (i : ι) (O : Set (ι → β)) : Prop := ∀ x ∈ O, ∀ y ∈ O, x i = y i

theorem goal [Nonempty γ] (J : Set ι) :
    Excludes (Obs (mentionSome (fun x b => f x = b)) D) constAt (fun _ => ()) Set.univ J ↔
      Cascade.Support.Relevance.Determines D f J := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy hJ
    by_contra hxy
    refine h {x, y} ⟨(graph_obsBase_iff f D _).2 ⟨x, y, hx, hy, hxy, rfl⟩, ?_⟩
    rintro i hi a (rfl | rfl) b (rfl | rfl)
    exacts [rfl, hJ i hi, (hJ i hi).symm, rfl]
  · rintro h O ⟨hO, hall⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (graph_obsBase_iff f D O).1 hO
    exact hxy (h x hx y hy fun i hi => hall i hi x (by simp) y (by simp))

end Task

#print axioms Task.goal
