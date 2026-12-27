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
  rw [Cascade.Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy hxy
    by_contra hne
    refine h {x, y} ⟨(graph_obsBase_iff f D _).2 ⟨x, y, hx, hy, hne, rfl⟩, ?_⟩
    intro i hi a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hxy i hi
    · exact (hxy i hi).symm
    · rfl
  · rintro h O ⟨hO, hc⟩
    obtain ⟨x, y, hx, hy, hne, rfl⟩ := (graph_obsBase_iff f D O).1 hO
    exact hne (h x hx y hy fun i hi => hc i hi x (.inl rfl) y (.inr rfl))

end Task
