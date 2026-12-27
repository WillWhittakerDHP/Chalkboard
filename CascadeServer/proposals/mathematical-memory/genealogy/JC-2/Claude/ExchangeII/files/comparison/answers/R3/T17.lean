import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling.Remedies

theorem goal {X Y ι O κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  simp only [ReportSuffices, Cascade.Settling.settleable_zero_iff]
  constructor
  · rintro ⟨f, h⟩
    choose y hy using h
    exact ⟨y, fun x => ⟨f x, hy (f x) x ⟨trivial, rfl⟩⟩⟩
  · rintro ⟨y, hy⟩
    choose f hf using hy
    exact ⟨f, fun b => ⟨y b, by rintro x ⟨-, rfl⟩; exact hf x⟩⟩

end Task
