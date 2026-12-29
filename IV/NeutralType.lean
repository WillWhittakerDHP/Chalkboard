import Cascade.PriorArt.Incomplete
namespace Cascade.State.Observation.Restriction
variable {M A : Type}
theorem neutral (R : Set M) (q : M → A) : q '' R = q '' R := rfl

end Cascade.State.Observation.Restriction
