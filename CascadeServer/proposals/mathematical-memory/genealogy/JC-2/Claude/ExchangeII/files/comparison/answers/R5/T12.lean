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
  have hl : IsLowerSet ({∅} : Set (Set Unit)) := by
    intro a b hab ha
    have : a = ∅ := ha
    subst this
    exact Set.subset_empty_iff.1 hab
  have := (@h Unit Set.univ Set.finite_univ {∅} hl rfl).2 (by
    intro a ha b hb hne
    exact absurd (ha.1.2.trans hb.1.2.symm) hne)
  obtain ⟨β, L, hL, -⟩ := this
  have : () ∈ OutcomeCells.cell Set.univ L (L ()) := ⟨trivial, rfl⟩
  rw [show OutcomeCells.cell Set.univ L (L ()) = ∅ from hL (L ())] at this
  exact this

end Task
