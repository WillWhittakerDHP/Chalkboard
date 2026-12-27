import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Inquiry.Revision.Redesignation
set_option autoImplicit false
namespace D2.P05
open Cascade.Inquiry.ChangeVersusRevision Cascade.Inquiry.Revision.Redesignation

/-- Side result, from the first theorem's setting only: moving a ground from the first coordinate to the second is
harmless for all other grounds exactly when the law preserves its truth value. -/
theorem move_iff {W : Type} (τ : W → W → Prop) (ψ : Set W) :
    (∀ A φ : Set W, present (lawful τ ∩ before (A ∩ ψ) ∩ after φ) = present (lawful τ ∩ before A ∩ after (φ ∩ ψ))) ↔
      ∀ w w', τ w w' → (w ∈ ψ ↔ w' ∈ ψ) := by
  simp only [← update_eq_present]
  constructor
  · intro h w w' ht
    have := Set.ext_iff.1 (h {w} {w'}) w'
    simpa [update, Organization.Incidence.exImg, ht] using this
  · intro h A φ
    ext w'
    constructor
    · rintro ⟨⟨w, ⟨hA, hψ⟩, ht⟩, hφ⟩; exact ⟨⟨w, hA, ht⟩, hφ, (h w w' ht).1 hψ⟩
    · rintro ⟨⟨w, hA, ht⟩, hφ, hψ⟩; exact ⟨⟨w, ⟨hA, (h w w' ht).2 hψ⟩, ht⟩, hφ⟩

/-- The second theorem is an evaluation true of every reflexive relation in place of implication. -/
theorem second_is_reflexivity (x : Traj) : Linked (glue x x) := fun _ h => h
end D2.P05
#print axioms D2.P05.move_iff
#print axioms D2.P05.second_is_reflexivity
