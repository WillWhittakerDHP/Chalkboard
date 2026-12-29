import CascadeMemory.State.Observation.Distinguishability

namespace Assisted

variable {M A : Type*}

def guaranteed (R : Set M) (q : M → A) : Set A :=
  {a | R.Nonempty ∧ ∀ m ∈ R, q m = a}

theorem test (R : Set M) (q : M → A) (a : A) :
    a ∈ guaranteed R q ↔ q '' R = {a} := by
  constructor
  · rintro ⟨⟨m, hm⟩, hall⟩
    ext b
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact Set.mem_singleton_iff.mpr (hall n hn)
    · intro hb
      have hba : b = a := Set.mem_singleton_iff.mp hb
      exact ⟨m, hm, (hall m hm).trans hba.symm⟩
  · intro h
    have ha : a ∈ q '' R := by
      rw [h]
      exact Set.mem_singleton a
    obtain ⟨m, hm, _⟩ := ha
    refine ⟨⟨m, hm⟩, ?_⟩
    intro n hn
    have hn' : q n ∈ q '' R := ⟨n, hn, rfl⟩
    rw [h] at hn'
    exact Set.mem_singleton_iff.mp hn'

end Assisted
