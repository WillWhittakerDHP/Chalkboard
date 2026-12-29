import CascadeMemory.State.Observation.Distinguishability

namespace Cascade.State.Observation.Restriction

-- Positive control. No rival import or name in this file.
def sharedOutputs {M A : Type*} (R : Set M) (q : M → Set A) : Set A :=
  {a | ∀ m ∈ R, a ∈ q m}

end Cascade.State.Observation.Restriction
