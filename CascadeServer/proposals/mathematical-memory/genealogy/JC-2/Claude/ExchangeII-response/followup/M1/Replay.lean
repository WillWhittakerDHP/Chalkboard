import Engine
import New
import Prediction
import B5Compare
import Plants
/-! Replays of the calibration links.  `link` is the script; the lines after it are what a person adds. -/
set_option autoImplicit false
/-- Route the script ranks first among sound ones: B5's list, the corpus equivalence for pairs; a person adds arithmetic only. -/
theorem blocker_by_B5 : B4.Blocker := by
  unfold B4.Blocker
  link [B5.Compare.exists_lasting_cubic, Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_iff_pairs]
  rename_i h _
  refine h.trans ?_
  rw [Set.ncard_univ, one_mul, pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
#print axioms blocker_by_B5
/-- The known route: B3's list and B4's lemma on pairs, both found; a person adds arithmetic and the change of words. -/
theorem blocker_by_B3 : B4.Blocker := by
  unfold B4.Blocker
  link [B3.New.list_settles_what_lasts, B4.pairs_of_strategy]
  · rename_i h _
    refine h.trans ?_
    rw [Finset.card_univ, Nat.card_eq_fintype_card, one_mul, pow_succ' _ 2]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.choose_le_pow _ _)
  · rename_i h
    exact B4.list_settles_lasting_iff.2 fun x _ y _ => h x (Finset.mem_univ _) y (Finset.mem_univ _)
#print axioms blocker_by_B3
/-- The fourth-power supply leaves an inequality that is false: seven states. -/
theorem fourth_power_gap : ¬ ∀ n : ℕ, n.choose 2 * n.choose 2 ≤ 1 * n ^ 3 := fun h => absurd (h 7) (by decide)
