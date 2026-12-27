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
  obtain ⟨β, L, h1, -⟩ := (h (X := Unit) (Γ := Set.univ) Set.finite_univ (𝓘 := {∅})
    (fun a b hb ha => by
      rw [Set.mem_singleton_iff] at ha ⊢
      subst ha
      exact Set.subset_eq_empty hb rfl) rfl).2 (by
      rintro a ⟨⟨-, ha⟩, -⟩ b ⟨⟨-, hb⟩, -⟩ hab
      exact absurd ((show a = ∅ from ha).trans (show b = ∅ from hb).symm) hab)
  have h2 : OutcomeCells.cell Set.univ L (L ()) = ∅ := h1 (L ())
  have h3 : () ∈ OutcomeCells.cell Set.univ L (L ()) := ⟨trivial, rfl⟩
  rw [h2] at h3
  exact h3

end Task
