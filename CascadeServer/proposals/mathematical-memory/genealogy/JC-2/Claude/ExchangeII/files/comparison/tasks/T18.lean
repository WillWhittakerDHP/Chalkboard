import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Withdrawal (Warrants)

theorem goal {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem a S) ↔ (⋃ S ∈ 𝒮, fam base prem S) ∈ mentionSome R := by sorry

end Task
