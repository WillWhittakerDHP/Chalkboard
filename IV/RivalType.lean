import Cascade.PriorArt.Incomplete
namespace Cascade.State.Observation.Restriction
variable {M A : Type}
theorem rivalInType (R : Set M) (q : M → A) :
    PriorArt.Incomplete.certVal R q = PriorArt.Incomplete.certVal R q := rfl

end Cascade.State.Observation.Restriction
