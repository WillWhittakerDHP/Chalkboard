import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Withdrawal (Warrants)

theorem goal {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem a S) ↔ (⋃ S ∈ 𝒮, fam base prem S) ∈ mentionSome R := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun m hm => ?_⟩
    simp only [Set.mem_iUnion] at hm
    obtain ⟨S, hS, hm⟩ := hm
    exact ha S hS m hm
  · rintro ⟨a, ha⟩
    exact ⟨a, fun S hS m hm => ha m (Set.mem_biUnion hS hm)⟩

end Task
#print axioms Task.goal
