import CascadeMemory.State.Observation.Distinguishability

namespace Solo

variable {M A : Type*}

def guaranteed (R : Set M) (q : M → A) : Set A :=
  {a | ∀ m ∈ R, q m = a}

theorem test (R : Set M) (q : M → A) (a : A) :
    a ∈ guaranteed R q ↔ q '' R ⊆ {a} := by
  constructor
  · intro h b hb
    obtain ⟨m, hm, rfl⟩ := hb
    exact h m hm
  · intro h m hm
    exact h ⟨m, hm, rfl⟩

end Solo
