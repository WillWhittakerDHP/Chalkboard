import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling.Remedies

theorem goal {X Y ι O κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  constructor
  · rintro ⟨f, h⟩
    choose y hy using fun b => (Cascade.Settling.settleable_zero_iff ..).1 (h b)
    exact ⟨y, fun x => ⟨f x, hy (f x) x ⟨trivial, rfl⟩⟩⟩
  · rintro ⟨y, h⟩
    choose f hf using h
    refine ⟨f, fun b => (Cascade.Settling.settleable_zero_iff ..).2 ⟨y b, ?_⟩⟩
    rintro x ⟨-, rfl⟩
    exact hf x

end Task

#print axioms Task.goal
