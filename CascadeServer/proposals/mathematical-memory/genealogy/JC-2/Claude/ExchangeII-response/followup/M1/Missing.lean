import CascadeMemory.Family.UpperSets.IdentificationCost
import CascadeMemory.Form.Splits.ThreeCases
import CascadeMemory.Language.Preservation.HomomorphismPreservation
/-! The three best proposals that fail, each with the proposition it lacks, and what that proposition is worth. -/
set_option autoImplicit false
namespace Missing

/-! ## 1. `interval_worst_case` from `settleable_succ_iff`: one good first comparison -/
section
open Cascade.Family.UpperSets Cascade.Family.UpperSets.Boundary Cascade.Settling
variable {n : ℕ}

/-- The boundary members of `U` that `L` and `H` leave open. -/
def free (L H U : Set (Set (Fin n))) : Set (Set (Fin n)) := {K ∈ minimals U | K ∉ L} ∪ {K ∈ maximalsCompl U | K ∈ H}

/-- Some one comparison lowers the largest number of open boundary members, whichever way it falls. -/
def Pivot : Prop := ∀ (n m : ℕ) (L H : Set (Set (Fin n))), (∀ U ∈ Interval L H, (free L H U).ncard ≤ m + 1) →
  ∃ K, (∀ U ∈ Interval (insert K L) H, (free (insert K L) H U).ncard ≤ m) ∧
    ∀ U ∈ Interval L (H \ {K}), (free L (H \ {K}) U).ncard ≤ m

theorem cell_true (L H : Set (Set (Fin n))) (K : Set (Fin n)) {o : Prop} (ho : o) :
    cell (fun K U => K ∈ U) (Interval L H) K o = Interval (insert K L) H := by
  ext U
  simp only [cell, Boundary.Interval, Set.mem_ofPred_eq, Set.insert_subset_iff, eq_true ho, eq_iff_iff, iff_true]
  tauto

theorem cell_false (L H : Set (Set (Fin n))) (K : Set (Fin n)) {o : Prop} (ho : ¬ o) :
    cell (fun K U => K ∈ U) (Interval L H) K o = Interval L (H \ {K}) := by
  ext U
  simp only [cell, Boundary.Interval, Set.mem_ofPred_eq, Set.subset_sdiff, Set.disjoint_singleton_right, eq_false ho, eq_iff_iff, iff_false]
  tauto

theorem free_empty {L H U V : Set (Set (Fin n))} (hU : U ∈ Interval L H) (hV : V ∈ Interval L H) (h : free L H U = ∅) :
    U = V := by
  apply Set.Subset.antisymm
  · intro K hK
    obtain ⟨M, hM, hMK⟩ := exists_minimal_le_of_mem hK
    by_contra hn
    exact h.le (.inl ⟨hM, fun hL => hn (hV.1 hMK (hV.2.1 hL))⟩ : M ∈ free L H U)
  · intro K hK
    by_contra hn
    obtain ⟨M, hKM, hM⟩ := (Set.toFinite Uᶜ).exists_le_maximal hn
    exact h.le (.inr ⟨hM, hV.2.2 (hV.1 hKM hK)⟩ : M ∈ free L H U)

theorem interval_of_pivot (h : Pivot) : interval_worst_case.statement := by
  intro n m
  induction m with
  | zero =>
    intro L H hb
    refine (settleable_zero_iff ..).2 ?_
    by_cases hne : (Interval L H).Nonempty
    · obtain ⟨V, hV⟩ := hne
      exact ⟨V, fun U hU => free_empty hU hV ((Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 (hb U hU)))⟩
    · exact ⟨∅, fun U hU => (hne ⟨U, hU⟩).elim⟩
  | succ m ih =>
    intro L H hb
    obtain ⟨K, h1, h2⟩ := h n m L H hb
    refine (settleable_succ_iff ..).2 (.inr ⟨K, trivial, fun o => ?_⟩)
    by_cases ho : o
    · rw [cell_true L H K ho]; exact ih _ _ h1
    · rw [cell_false L H K ho]; exact ih _ _ h2

theorem free_of_answer {L H U y : Set (Set (Fin n))} (hU : U ∈ Interval L H) (hy : ∀ V ∈ Interval L H, V = y) :
    free L H U = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro K (⟨hK, hL⟩ | ⟨hK, hH⟩)
  · have hV : U \ {K} ∈ Interval L H := ⟨isUpperSet_diff_minimal hU.1 hK,
      fun x hx => ⟨hU.2.1 hx, by rintro rfl; exact hL hx⟩, Set.sdiff_subset.trans hU.2.2⟩
    exact (((hy _ hU).trans (hy _ hV).symm).le hK.1).2 rfl
  · have hV : insert K U ∈ Interval L H := by
      refine ⟨?_, hU.2.1.trans (Set.subset_insert _ _), Set.insert_subset hH hU.2.2⟩
      rintro a b hab (rfl | ha)
      · by_contra hb
        have hb' : b ∉ U := fun h => hb (.inr h)
        exact hb (.inl (le_antisymm (hK.2 hb' hab) hab))
      · exact .inr (hU.1 hab ha)
    exact hK.1 (((hy _ hV).trans (hy _ hU).symm).le (.inl rfl))

/-- Every strategy needs as many comparisons as there are open boundary members. -/
theorem free_le (m : ℕ) : ∀ {L H : Set (Set (Fin n))}, Settleable (fun U y => U = y) (fun K U => K ∈ U) Set.univ m (Interval L H) →
    ∀ U ∈ Interval L H, (free L H U).ncard ≤ m := by
  induction m with
  | zero =>
    intro L H h U hU
    obtain ⟨y, hy⟩ := (settleable_zero_iff ..).1 h
    simp [free_of_answer hU hy]
  | succ m ih =>
    intro L H h U hU
    obtain ⟨y, hy⟩ | ⟨K, -, hK⟩ := (settleable_succ_iff ..).1 h
    · simp [free_of_answer hU hy]
    by_cases hKU : K ∈ U
    · have h1 := hK True
      rw [cell_true L H K trivial] at h1
      have h2 := ih h1 U ⟨hU.1, Set.insert_subset hKU hU.2.1, hU.2.2⟩
      refine (Set.ncard_le_ncard (t := insert K (free (insert K L) H U)) ?_ (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ h2))
      rintro M (⟨hM, hL⟩ | hM)
      · by_cases e : M = K
        exacts [.inl e, .inr (.inl ⟨hM, by rintro (h | h); exacts [e h, hL h]⟩)]
      · exact .inr (.inr hM)
    · have h1 := hK False
      rw [cell_false L H K id] at h1
      have h2 := ih h1 U ⟨hU.1, hU.2.1, fun x hx => ⟨hU.2.2 hx, by rintro rfl; exact hKU hx⟩⟩
      refine (Set.ncard_le_ncard (t := insert K (free L (H \ {K}) U)) ?_ (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ h2))
      rintro M (hM | ⟨hM, hH⟩)
      · exact .inr (.inl hM)
      · by_cases e : M = K
        exacts [.inl e, .inr (.inr ⟨hM, hH, e⟩)]

/-- The missing step is exactly as strong as the open statement. -/
theorem interval_iff_pivot : interval_worst_case.statement ↔ Pivot := by
  refine ⟨fun h n m L H hb => ?_, interval_of_pivot⟩
  obtain ⟨y, hy⟩ | ⟨K, -, hK⟩ := (settleable_succ_iff ..).1 (h n (m + 1) L H hb)
  · refine ⟨∅, fun U hU => ?_, fun U hU => ?_⟩
    · rw [free_of_answer hU fun V hV => hy V ⟨hV.1, (Set.subset_insert _ _).trans hV.2.1, hV.2.2⟩]; simp
    · rw [free_of_answer hU fun V hV => hy V ⟨hV.1, hV.2.1, hV.2.2.trans Set.sdiff_subset⟩]; simp
  · have h1 := hK True
    have h2 := hK False
    rw [cell_true L H K trivial] at h1
    rw [cell_false L H K id] at h2
    exact ⟨K, free_le m h1, free_le m h2⟩
end

/-! ## 2. `finite_homomorphism_preservation` from `exists_tables_of_posEx` -/
section
open Cascade.Language Cascade.Language.Definability
/-- A sentence kept by maps between visible supported tables agrees on those tables with a positive existential one. -/
def TableForm : Prop := ∀ (σ : Signature) (ψ : Formula σ),
  (∀ U V : Table σ, U.Supported → U.toInterp.Visible → V.Supported → V.toInterp.Visible →
    HomLE U.toInterp V.toInterp → sat U.toInterp Assign.empty ψ → sat V.toInterp Assign.empty ψ) →
  ∃ φ : Formula σ, φ.PosEx ∧ ∀ V : Table σ, V.Supported → V.toInterp.Visible →
    (sat V.toInterp Assign.empty ψ ↔ sat V.toInterp Assign.empty φ)

theorem preservation_iff_tableForm : finite_homomorphism_preservation.statement ↔ TableForm := by
  constructor
  · intro h σ ψ hψ
    obtain ⟨ts, h1, h2⟩ := h σ ψ hψ
    obtain ⟨φ, hφ, hd⟩ := upset_defined ts h1
    exact ⟨φ, hφ, fun V hS hV => (h2 V hS hV).trans (hd _ _).symm⟩
  · intro h σ ψ hψ
    obtain ⟨φ, hφ, h2⟩ := h σ ψ hψ
    obtain ⟨ts, h1, hd⟩ := exists_tables_of_posEx hφ
    exact ⟨ts, h1, fun V hS hV => (h2 V hS hV).trans (hd _ _)⟩
end

/-! ## 3. `single_case_le_five_bits` from `three_cases_decide` -/
section
open Cascade.Form.Splits Cascade.Form.Splits.RivalRoots
/-- On at most five bits, where three cases decide, one of all cases does. -/
def Merge : Prop := ∀ n ≤ 5, ∀ (P Q : Fin n → Bool) (Γ C : Set (Fin n → Bool)), P.Surjective → Q.Surjective → Rival P Q Γ C →
  (∃ u v w, ∀ C', C' ∩ Γ = C ∩ Γ → ¬ (RelSplits P (Γ ∪ {u, v, w}) C' ∧ RelSplits Q (Γ ∪ {u, v, w}) C'ᶜ)) →
    ∃ x, ∀ C', C' ∩ Γ = C ∩ Γ → ¬ (RelSplits P (Γ ∪ {x}) C' ∧ RelSplits Q (Γ ∪ {x}) C'ᶜ)

theorem single_iff_merge : single_case_le_five_bits.statement ↔ Merge := by
  refine ⟨fun h n hn P Q Γ C hP hQ hR _ => h n hn P Q Γ C hP hQ hR, fun h n hn P Q Γ C hP hQ hR => h n hn P Q Γ C hP hQ hR ?_⟩
  have two {P : Fin n → Bool} (hP : P.Surjective) : ∃ i j, P i ≠ P j := by
    obtain ⟨i, hi⟩ := hP true
    obtain ⟨j, hj⟩ := hP false
    exact ⟨i, j, by simp [hi, hj]⟩
  exact three_cases_decide (two hP) (two hQ) hR.2.2
end
end Missing
#print axioms Missing.interval_iff_pivot
#print axioms Missing.preservation_iff_tableForm
#print axioms Missing.single_iff_merge
