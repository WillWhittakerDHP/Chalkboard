import Prediction
import B5Compare
/-! B4's "undecided" statement follows from B5's cubic bound. -/
open Cascade.Inquiry.DisturbingTests.AdaptivePlans in
theorem V2.blocker : B4.Blocker := ⟨1, fun X E Y A _ M f h => by
  obtain ⟨w, hl, hw⟩ := B5.Compare.exists_lasting_cubic (M := M) (f := f) Set.finite_univ (fun _ _ _ => trivial)
    ((B5.Compare.exists_lasting_partIssue_iff_pairs Set.finite_univ (fun _ _ _ => trivial)).1 h)
  refine ⟨w, hl.trans ?_, hw⟩
  rw [Set.ncard_univ, one_mul, pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)⟩
#print axioms V2.blocker
