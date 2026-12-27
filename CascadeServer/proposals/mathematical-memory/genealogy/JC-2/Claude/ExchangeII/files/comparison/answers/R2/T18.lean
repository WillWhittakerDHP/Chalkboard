import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Withdrawal (Warrants)

theorem goal {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem a S) ↔ (⋃ S ∈ 𝒮, fam base prem S) ∈ mentionSome R := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨S, hS, hm⟩ := Set.mem_iUnion₂.1 hm
    exact h S hS m hm
  · rintro ⟨a, h⟩
    exact ⟨a, fun S hS m hm => h m (Set.mem_iUnion₂.2 ⟨S, hS, hm⟩)⟩

end Task

#print axioms Task.goal
