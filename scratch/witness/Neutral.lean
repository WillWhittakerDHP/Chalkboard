import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- The rival is in neither the statement nor the proof. -/
theorem neutral (Γ : Set M) (q : M → A) (a : A) (h : Cascade.Answer.Field.Determined Γ q a) : Cascade.Answer.Field.Determined Γ q a := h

end Jc34Witness
