import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- The statement is neutral; the proof goes through the rival and back. -/
theorem by_the_rival [Nontrivial A] (Γ : Set M) (q : M → A) (a : A) (h : Cascade.Answer.Field.Determined Γ q a) :
    Cascade.Answer.Field.Determined Γ q a :=
  (Cascade.Correspondence.Incomplete.determined_iff_certVal Γ q a).mpr ((Cascade.Correspondence.Incomplete.determined_iff_certVal Γ q a).mp h)

end Jc34Witness
