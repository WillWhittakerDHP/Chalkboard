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
  unfold Excludes Cascade.Support.Relevance.Determines
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    have hO : ({x, y} : Set (ι → β)) ∈ Obs (mentionSome (fun x b => f x = b)) D :=
      (graph_obsBase_iff f D _).2 ⟨x, y, hx, hy, hne, rfl⟩
    refine h {x, y} ⟨hO, fun i hi a ha b hb => ?_⟩ (Set.mem_univ _)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [rfl, hJ i hi, (hJ i hi).symm, rfl]
  · rintro h O ⟨hO, hc⟩ -
    obtain ⟨x, y, hx, hy, hne, rfl⟩ := (graph_obsBase_iff f D _).1 hO
    exact hne (h x hx y hy fun i hi => hc i hi x (by simp) y (by simp))

end Task
#print axioms Task.goal
