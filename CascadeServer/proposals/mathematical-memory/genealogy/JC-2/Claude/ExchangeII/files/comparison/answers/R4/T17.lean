import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling.Remedies

theorem goal {X Y ι O κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  have z : ∀ S : Set X, Cascade.Settling.Settleable R t A 0 S ↔ ∃ y, ∀ x ∈ S, R x y := by
    intro S
    constructor
    · rintro ⟨σ, hw, hs⟩
      cases σ with
      | done y => exact ⟨y, hs⟩
      | ask i k => exact hw.elim
    · rintro ⟨y, hy⟩
      exact ⟨.done y, trivial, hy⟩
  constructor
  · rintro ⟨f, hf⟩
    choose y hy using fun b => (z _).1 (hf b)
    exact ⟨y, fun x => ⟨f x, hy (f x) x ⟨trivial, rfl⟩⟩⟩
  · rintro ⟨y, hy⟩
    choose f hf using hy
    refine ⟨f, fun b => (z _).2 ⟨y b, fun x hx => ?_⟩⟩
    exact hx.2 ▸ hf x

end Task

#print axioms Task.goal
