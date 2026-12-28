import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
/-! `exists_greatest_of_injective` with a length, from `G2.separate_sharp`. -/
set_option autoImplicit false
namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
variable {X E Y : Type} {M : Model X E Y}

theorem exists_greatest_of_injective_length [Finite X] (h : ∀ e, Function.Injective (M.effect e)) :
    ∃ w : List E, w.length ≤ (Nat.card X).choose 2 ∧ ∀ t, M.Refines (fun _ => True) (preset w) t := by
  classical
  have := Fintype.ofFinite X
  have rd (w : List E) (x : X) : M.run (preset w) x = Acts.readings M.read M.effect w x := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => exact congrArg (List.cons _) (ih _)
  have inj (u : List E) : Function.Injective (Acts.after M.effect u) := by
    induction u with
    | nil => exact fun _ _ h => h
    | cons e u ih => exact fun a b k => h e (ih k)
  obtain ⟨w, hl, hw⟩ := G2.separate_sharp (read := M.read) (eff := M.effect) (F := Finset.univ) (U := Finset.univ)
    (fun _ _ _ => Finset.mem_univ _) subset_rfl fun u => (inj u).injOn
  refine ⟨w, by simpa [Nat.card_eq_fintype_card] using hl, fun t x x' _ _ hr => ?_⟩
  have tw := hw x (Finset.mem_univ _) x' (Finset.mem_univ _) (by rwa [← rd, ← rd])
  -- some list undoes `w`
  let σ : Equiv.Perm X := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj w))
  have pw (k : ℕ) (z : X) : Acts.after M.effect (List.replicate k w).flatten z = (σ ^ k) z := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, Acts.after_append, ih, pow_succ]; rfl
  have undo (z : X) : Acts.after M.effect (List.replicate (orderOf σ - 1) w).flatten (Acts.after M.effect w z) = z := by
    rw [pw]
    change (σ ^ (orderOf σ - 1) * σ) z = z
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]; rfl
  have := tw.after (List.replicate (orderOf σ - 1) w).flatten
  rw [undo, undo] at this
  exact M.run_eq_of_run_preset_eq t fun v => by rw [rd, rd]; exact this v
#print axioms exists_greatest_of_injective_length
end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
