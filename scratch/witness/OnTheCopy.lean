import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- The rival written out again. -/
def again (Γ : Set M) (q : M → A) : Set A := certInter Γ (fun m => {q m})

theorem on_the_copy (Γ : Set M) (q : M → A) : again Γ q = again Γ q := rfl

end Jc34Witness
