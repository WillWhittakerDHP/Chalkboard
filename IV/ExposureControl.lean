import Cascade.PriorArt.Incomplete

namespace Cascade.State.Observation.Restriction

-- Deliberately exposed positive control for the post-check similarity suggestion.
def singletonIntersection {M A : Type*} (Γ : Set M) (q : M → A) : Set A :=
  PriorArt.Incomplete.certInter Γ (fun m => {q m})

end Cascade.State.Observation.Restriction
