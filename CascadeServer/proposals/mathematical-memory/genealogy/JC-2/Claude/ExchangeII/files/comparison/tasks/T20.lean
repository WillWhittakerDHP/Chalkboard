import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Support.Resolution.ObstructionCatalogue Cascade.Inquiry.RestrictionFutures

variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

def constAt (i : ι) (O : Set (ι → β)) : Prop := ∀ x ∈ O, ∀ y ∈ O, x i = y i

theorem goal [Nonempty γ] (J : Set ι) :
    Excludes (Obs (mentionSome (fun x b => f x = b)) D) constAt (fun _ => ()) Set.univ J ↔
      Cascade.Support.Relevance.Determines D f J := by sorry

end Task
