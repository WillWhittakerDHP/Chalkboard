import CascadeMemory.Inquiry.WarrantedDates.Warranted

namespace Cascade.Trial.Moved
open Cascade.Inquiry.WarrantedDates

theorem relocated :
    let C : Bool → ℕ → Prop := fun b t => if b then (t = 0 ∨ t = 2) else t ≤ 1
    ¬ ({t | C true t} : Set ℕ).OrdConnected ∧ warranted Set.univ C = {0} := by
  intro C
  constructor
  · intro h
    have h1 : (1 : ℕ) ∈ ({t | C true t} : Set ℕ) :=
      h.out (show C true 0 by simp [C]) (show C true 2 by simp [C]) ⟨by norm_num, by norm_num⟩
    simp [C] at h1
  · ext t
    simp only [warranted, Set.mem_univ, true_implies, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := h true
      have h2 := h false
      simp [C] at h1 h2
      omega
    · rintro rfl b
      cases b <;> simp [C]

theorem changed :
    let C : Bool → ℕ → Prop := fun b t => if b then t ≠ 1 else t ≠ 3
    (∀ b, ∃ t, ¬ C b t) ∧ ¬ ∃ t, ∀ b, ¬ C b t := by
  intro C
  refine ⟨fun b => ?_, ?_⟩
  · cases b
    · exact ⟨3, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
  · rintro ⟨t, ht⟩
    have h1 := ht true
    have h2 := ht false
    simp [C] at h1 h2
    omega

end Cascade.Trial.Moved
