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
  have := (@h Unit Set.univ Set.finite_univ {∅} (by intro a b hb ha; exact Set.subset_empty_iff.1 (ha ▸ hb)) rfl).2 (by
    rintro a ⟨⟨-, ha⟩, -⟩ b ⟨⟨-, hb⟩, -⟩ hab
    exact absurd (Eq.trans ha (Eq.symm hb)) hab)
  obtain ⟨β, L, hL, -⟩ := this
  have h1 : OutcomeCells.cell Set.univ L (L ()) = ∅ := hL (L ())
  have h2 : () ∈ OutcomeCells.cell Set.univ L (L ()) := ⟨trivial, rfl⟩
  rw [h1] at h2
  exact h2

end Task
