import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- Proved by `rfl`, and its statement names the rival. -/
theorem harmless (Γ : Set M) (q : M → A) : certVal Γ q = certVal Γ q := rfl

end Jc34Witness
