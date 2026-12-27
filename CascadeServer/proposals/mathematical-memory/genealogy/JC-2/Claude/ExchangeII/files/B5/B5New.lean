import B5Rounds
import B5Acting
import B5Cube

/-! # Consequences and small examples (Mathlib and the theory files only) -/

namespace B5
variable {X Y ι O : Type*}

/-- Whatever any number of freely chosen tests from `A` can settle is settled within `|A| (W + 1)` dated rounds, if each
test of `A` is offered at least once in any `W + 1` consecutive rounds. -/
theorem dated_of_settled [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Finset ι} {T : ℕ → Set ι} {W m : ℕ}
    {Γ : Set X} (hT : ∀ d, (T d).Nonempty) (hA : ∀ i ∈ A, ∀ d, ∃ w ≤ W, i ∈ T (d + w))
    (h : Settled R t (A : Set ι) m Γ) : Dated R t (A.card * (W + 1)) T Γ :=
  Settled.dated hT hA le_rfl ((settled_card_iff le_rfl).2 fun _ hΔ hne ha => h.shared_of_agree hΔ hne ha)

/-! ## Small examples for the list of capabilities -/

/-- On a finite set every failure contains a smallest one. -/
theorem exists_minimal_not_shared {R : X → Y → Prop} {S : Set X} (hS : S.Finite) (h : ¬ Shared R S) :
    ∃ T ⊆ S, Minimal (fun T => ¬ Shared R T) T := by
  have hf : {T | T ⊆ S ∧ ¬ Shared R T}.Finite := hS.finite_subsets.subset fun _ h => h.1
  obtain ⟨T, hT, hm⟩ := hf.exists_minimal ⟨S, subset_rfl, h⟩
  exact ⟨T, hT.1, hT.2, fun U hU hUT => hm ⟨hUT.trans hT.1, hU⟩ hUT⟩

/-- Three situations, each excluding one response: every two share a response and all three do not. -/
theorem pairs_do_not_decide : (∀ x y : Fin 3, Shared (fun x a : Fin 3 => a ≠ x) {x, y}) ∧
    ¬ Shared (fun x a : Fin 3 => a ≠ x) Set.univ := by
  refine ⟨fun x y => ?_, fun h => shared_ne_iff.1 h rfl⟩
  have : ∀ x y : Fin 3, ∃ a, a ≠ x ∧ a ≠ y := by decide
  obtain ⟨a, h1, h2⟩ := this x y
  exact ⟨a, by rintro _ (rfl | rfl) <;> assumption⟩

/-- Overlapping answers: no single-valued answer resolves the same sets as the responses `0`, on `{0, 1}`, and `1`, on
`{1, 2}`. -/
theorem overlap_not_partition : ¬ ∃ (A : Type) (q : Fin 3 → A), ∀ S : Set (Fin 3),
    Shared (fun x a => q x = a) S ↔ Shared (fun (x : Fin 3) (b : Bool) => if b then x ≠ 0 else x ≠ 2) S := by
  rintro ⟨A, q, h⟩
  have h01 := (h {0, 1}).2 ⟨false, by simp⟩
  have h12 := (h {1, 2}).2 ⟨true, by simp⟩
  rw [shared_eq_iff_of (.inl (by simp))] at h01 h12
  obtain ⟨b, hb⟩ := (h {0, 2}).1 ⟨q 1, by
    rintro _ (rfl | rfl)
    exacts [h01 _ (by simp) _ (by simp), h12 _ (by simp) _ (by simp)]⟩
  cases b
  · exact absurd (hb 2 (by simp)) (by simp)
  · exact absurd (hb 0 (by simp)) (by simp)

/-- "Name a number at least as large" fails on every infinite set of numbers and has no smallest failure. -/
theorem no_smallest_failure : ¬ Shared (· ≤ · : ℕ → ℕ → Prop) Set.univ ∧
    ¬ ∃ T, Minimal (fun T => ¬ Shared (· ≤ · : ℕ → ℕ → Prop) T) T := by
  refine ⟨fun ⟨y, hy⟩ => absurd (hy (y + 1) trivial) (by omega), fun ⟨T, hT, hm⟩ => ?_⟩
  have hne : T.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hT (h ▸ shared_empty)
  obtain ⟨a, ha⟩ := hne
  have := hm (y := T \ {a}) (fun ⟨y, hy⟩ => hT ⟨max y a, fun x hx => ?_⟩) Set.sdiff_subset ha
  · exact this.2 rfl
  · by_cases hxa : x = a
    · exact hxa ▸ le_max_right _ _
    · exact (hy x ⟨hx, hxa⟩).trans (le_max_left _ _)

end B5
