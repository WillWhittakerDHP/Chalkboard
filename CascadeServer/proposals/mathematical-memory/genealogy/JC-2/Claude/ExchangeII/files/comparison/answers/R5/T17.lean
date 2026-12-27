import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling.Remedies

theorem goal {X Y ι O κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  constructor
  · rintro ⟨f, hf⟩
    have : ∀ b : κ, ∃ y : Y, ∀ x, f x = b → R x y := by
      intro b
      obtain ⟨σ, hw, hs⟩ := hf b
      cases σ with
      | done y => exact ⟨y, fun x hx => hs x ⟨trivial, hx⟩⟩
      | ask i k => exact hw.elim
    choose y hy using this
    exact ⟨y, fun x => ⟨f x, hy _ x rfl⟩⟩
  · rintro ⟨y, hy⟩
    choose f hf using hy
    refine ⟨f, fun b => ⟨.done (y b), trivial, ?_⟩⟩
    rintro x ⟨-, rfl⟩
    exact hf x

end Task
