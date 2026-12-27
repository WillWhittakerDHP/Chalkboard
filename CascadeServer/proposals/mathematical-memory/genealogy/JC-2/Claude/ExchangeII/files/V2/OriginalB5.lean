import B5Compare
/-! Capability 16, criterion for the original value by strategies, from B5's `exists_settlesPresent_iff_wins` and `not_wins_iff`. -/
set_option autoImplicit false
namespace V2.B5S
open B5 B5.Compare Cascade.Inquiry.DisturbingTests.AdaptivePlans Inquiry.Resolution
variable {X E Y A : Type}
def carry (M : Model X E Y) : Model (X × X) E Y := ⟨fun e p => M.read e p.2, fun e p => (p.1, M.effect e p.2)⟩
theorem carry_run (M : Model X E Y) (t : Tree E Y) (a x : X) : (carry M).run t (a, x) = M.run t x := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => exact congrArg _ (ih _ _)
theorem carry_fst (M : Model X E Y) (w : List E) (p : X × X) : ((carry M).final w p).1 = p.1 := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih => exact ih _
theorem original_settled_iff (M : Model X E Y) (q : X → A) (F : Set X) :
    (¬ ∃ t : Tree E Y, ∀ x ∈ F, ∀ y ∈ F, M.run t x = M.run t y → q x = q y) ↔
      ∃ C : Set (Set (X × X)), (fun x => (x, x)) '' F ∈ C ∧ ∀ S ∈ C,
        ¬ (S.Nonempty → S ∈ partIssue fun p : X × X => q p.1) ∧
        ∀ e ∈ (Set.univ : Set E), ∃ y, (carry M).effect e '' {p | p ∈ S ∧ (carry M).read e p = y} ∈ C := by
  refine Iff.trans (not_congr ?_) not_wins_iff
  refine Iff.trans (exists_congr fun t => ?_) (exists_settlesPresent_iff_wins (M := carry M) (I := partIssue fun p => q p.1))
  rw [settlesPresent_iff]
  simp only [Set.forall_mem_image, carry_run, carry_fst]
#print axioms original_settled_iff
end V2.B5S
