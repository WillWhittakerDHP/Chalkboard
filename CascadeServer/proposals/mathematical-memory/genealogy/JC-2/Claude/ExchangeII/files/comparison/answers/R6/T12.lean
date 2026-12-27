import CascadeMemory.Inquiry.Schema.OutcomeCells
import Mathlib

set_option autoImplicit false

namespace Task

open Cascade.Inquiry.Schema

theorem goal {X : Type} {Γ : Set X} (hΓ : Γ.Finite) {𝓘 : Set (Set X)} (hI : IsLowerSet 𝓘) (h0 : ∅ ∈ 𝓘) :
    (∃ (β : Type) (L : X → β), (∀ b, OutcomeCells.cell Γ L b ∈ 𝓘) ∧
      ∀ (γ : Type) (g : X → γ), (∀ c, OutcomeCells.cell Γ g c ∈ 𝓘) →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x') ↔
      {M | Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M}.PairwiseDisjoint id := by sorry

theorem disproof : ¬ (type_of% @goal) := by
  intro h
  have hI : IsLowerSet ({∅} : Set (Set Unit)) := fun a b hba (ha : a = ∅) =>
    Set.subset_empty_iff.1 (ha ▸ hba)
  have h1 := @h Unit Set.univ Set.finite_univ {∅} hI rfl
  have h2 : {M | Maximal (fun S : Set Unit => S ⊆ Set.univ ∧ S ∈ ({∅} : Set (Set Unit))) M}.PairwiseDisjoint id := by
    intro a ha b hb hab
    exact absurd (ha.1.2.trans hb.1.2.symm) hab
  obtain ⟨β, L, hL, _⟩ := h1.2 h2
  have h3 : () ∈ OutcomeCells.cell Set.univ L (L ()) := ⟨trivial, rfl⟩
  rw [hL (L ())] at h3
  exact h3

end Task
#print axioms Task.disproof
