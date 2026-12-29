import Cascade.PriorArt.Incomplete
namespace Cascade.State.Observation.Restriction
variable {M A : Type}
def allValues (R : Set M) (q : M → A) : Set A :=
  {a | ∀ m ∈ R, a ∈ ({q m} : Set A)}

theorem allValues_empty (q : M → A) : allValues ∅ q = Set.univ := by
  ext a
  simp [allValues]

end Cascade.State.Observation.Restriction
