import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling.Remedies

theorem goal {X Y ι O κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  constructor
  · rintro ⟨f, hf⟩
    have : ∀ j, ∃ y, ∀ x, f x = j → R x y := by
      intro j
      obtain ⟨σ, hw, hs⟩ := hf j
      cases σ with
      | done y => exact ⟨y, fun x hx => hs x ⟨trivial, hx⟩⟩
      | ask i k => exact hw.elim
    choose y hy using this
    exact ⟨y, fun x => ⟨f x, hy _ x rfl⟩⟩
  · rintro ⟨y, hy⟩
    choose f hf using hy
    refine ⟨f, fun j => ⟨.done (y j), trivial, fun x hx => ?_⟩⟩
    obtain ⟨_, rfl⟩ := hx
    exact hf x

end Task
#print axioms Task.goal
