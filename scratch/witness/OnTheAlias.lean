import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- The rival under another name. -/
def renamed (Γ : Set M) (q : M → A) : Set A := certVal Γ q

theorem on_the_alias (Γ : Set M) (q : M → A) : renamed Γ q = renamed Γ q := rfl

end Jc34Witness
