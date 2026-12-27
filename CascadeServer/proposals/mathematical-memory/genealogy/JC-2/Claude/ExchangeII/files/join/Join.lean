import New
import Prediction
/-! Edition B4 left `B4.Blocker` undecided. Edition B3, built without sight of it, proved the missing half. -/
open Cascade.Inquiry.DisturbingTests.AdaptivePlans _root_.Inquiry.Resolution
theorem asks_list {X E Y : Type} (M : Model X E Y) : ∀ (w : List E) (x : X), M.asks (preset w) x = w
  | [], _ => rfl
  | e :: w, x => congrArg (e :: ·) (asks_list M w _)
theorem blocker_holds : B4.Blocker := by
  refine ⟨1, fun X E Y A _ M f ⟨t, ht⟩ => ?_⟩
  have := Fintype.ofFinite X
  obtain ⟨w, hw, h⟩ := B3.New.list_settles_what_lasts (D := M) (F := Finset.univ) (f := f) (fun _ _ _ => Finset.mem_univ _)
    (fun x _ y _ => B4.pairs_of_strategy ht x (Set.mem_univ x) y (Set.mem_univ y))
  refine ⟨w, hw.trans ?_, B4.settles_lasting_iff.2 fun x _ y _ hr => ?_⟩
  · rw [Finset.card_univ, Nat.card_eq_fintype_card, one_mul]
    set n := Fintype.card X
    calc (n - 1) * n.choose 2 ≤ n * n ^ 2 := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.choose_le_pow n 2)
      _ = n ^ 3 := by ring
  · simp only [asks_list]; exact h x (Finset.mem_univ _) y (Finset.mem_univ _) hr
#print axioms blocker_holds
