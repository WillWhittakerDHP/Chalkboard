import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- An equality of answers with nothing of the answer field beneath it. -/
theorem bypass (q : M → A) (m : M) : q m = q m := rfl

end Jc34Witness
