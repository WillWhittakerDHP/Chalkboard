import C3.Main
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Organization.Supplier.Readings

/-! # Weaker hypotheses, common lemmas, and Mathlib in place of bespoke arguments -/

set_option autoImplicit false
namespace C3
open Cascade Inquiry.Resolution Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures
open Cascade.Inquiry.DisturbingTests AdaptivePlans
open BoundedDisturbance (Tree)

section Issues
variable {W : Type} {I : Issue W}

/-! ### Partition questions, over any set of situations -/

theorem pairwiseWitnessed_of_overlap (h0 : (∅ : Set W) ∈ I) (hf : Finitary I) (hc : OverlapUnionClosed I) :
    PairwiseWitnessed I := by
  intro Γ hΓ
  by_contra hn
  obtain ⟨T, hT, hfin, hTI⟩ := hf Γ hn
  obtain rfl | ⟨x, hx⟩ := T.eq_empty_or_nonempty
  · exact hTI h0
  have key : insert x T ∈ I := by
    refine hfin.induction_on_subset (motive := fun S _ => insert x S ∈ I) T ?_ fun {a S} ha _ _ ih => ?_
    · simpa using hΓ x (hT hx) x (hT hx)
    · have := hc _ _ (hΓ x (hT hx) a (hT ha)) ih ⟨x, by simp, by simp⟩
      rwa [show ({x, a} : Set W) ∪ insert x S = insert x (insert a S) by ext; simp; tauto] at this
  exact hTI (Set.insert_eq_of_mem hx ▸ key)

/-- **`partition_iff_overlapClosed` with `Finite W` removed.**  What finiteness supplied is that failure to resolve is
witnessed by finitely many situations, and a partition question always has that property. -/
theorem partition_iff_finitary_overlapClosed (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ Finitary I ∧ OverlapUnionClosed I := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨partIssue_finitary f, partIssue_overlapUnionClosed f⟩
  · exact fun h => (Cascade.Inquiry.Issues.PartitionDecomposition.partition_iff_pairwise_overlapClosed I hI).2
      ⟨pairwiseWitnessed_of_overlap hI.empty_mem h.1 h.2, h.2⟩

theorem partition_iff_overlapClosed [Finite W] (I : Issue W) (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ OverlapUnionClosed I :=
  (partition_iff_finitary_overlapClosed hI).trans
    (and_iff_right fun Γ h => ⟨Γ, subset_rfl, Set.toFinite Γ, h⟩)
example : @Inquiry.Resolution.partition_iff_overlapClosed = @partition_iff_overlapClosed := rfl

/-! ### Cells and obstructions: finiteness of the state, not of the world -/

theorem cells_resolve_iff (hI : IsLowerSet I) {ι : Type*} (C : ι → Set W) {Γ : Set W} (hΓ : ObsComplete I Γ) :
    (∀ i, Γ ∩ C i ∈ I) ↔ ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ i, S ⊆ C i := by
  constructor
  · rintro h ⟨S, hS, ho, i, hi⟩
    exact ho.1 (hI (Set.subset_inter hS hi) (h i))
  · intro h i
    by_contra hi
    obtain ⟨S, hS, ho⟩ := hΓ _ Set.inter_subset_left hi
    exact h ⟨S, hS.trans Set.inter_subset_left, ho, i, hS.trans Set.inter_subset_right⟩

theorem cells_resolve_iff_old [Finite W] {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {ι : Type} (C : ι → Set W) (Γ : Set W) :
    (∀ i, Γ ∩ C i ∈ I) ↔ ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ i, S ⊆ C i :=
  cells_resolve_iff (fun _ _ h => hdown _ _ h) C (obsComplete_of_finite I (Set.toFinite Γ))
example : @Cascade.Inquiry.Issues.MentionSome.cells_resolve_iff = @cells_resolve_iff_old := rfl

/-- The spelled-out hypothesis of 41 statements is Mathlib's `IsLowerSet`, by definition. -/
example : (∀ s t : Set W, t ⊆ s → s ∈ I → t ∈ I) = IsLowerSet I := rfl
end Issues

/-! ### A minimal member below a finite one, from Mathlib (was two lemmas, 18 lines) -/

theorem exists_ground_of_finite {α : Type} (U : Set (Set α)) {T : Set α} (hfin : T.Finite) (hT : T ∈ U) :
    ∃ S ⊆ T, Withdrawal.IsGround U S := by
  obtain ⟨S, hST, hS⟩ := (hfin.finite_subsets.inter_of_right U).exists_le_minimal (a := T) ⟨hT, Set.Subset.refl T⟩
  exact ⟨S, hST, hS.1.1, fun V hV hVU => hV.2 (hS.2 ⟨hVU, hV.1.trans hST⟩ hV.1)⟩
example : @Withdrawal.exists_ground_of_finite = @exists_ground_of_finite := rfl

/-! ### With finitely many readings a strategy has finitely many positions -/

theorem exists_finset_positions {E Y A : Type*} [Finite Y] (t : Tree E Y A) :
    ∃ S : Set (List E × E), S.Finite ∧ ∀ {X : Type*} (M : Model X E Y) x p e,
      p ++ [e] <+: (play M t x).1.map Prod.fst → (p, e) ∈ S := by
  induction t with
  | done => exact ⟨∅, Set.finite_empty, fun M x p e h => by simp [play] at h⟩
  | ask a k ih =>
    choose S hf hS using ih
    refine ⟨insert ([], a) (⋃ y, (fun q => (a :: q.1, q.2)) '' S y),
      (Set.finite_iUnion fun y => (hf y).image _).insert _, fun M x p e h => ?_⟩
    simp only [play, List.map_cons] at h
    rcases p with _ | ⟨b, p⟩
    · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h
      exact .inl rfl
    · obtain ⟨rfl, h⟩ := List.cons_prefix_cons.1 h
      exact .inr (Set.mem_iUnion.2 ⟨_, _, hS _ M _ p e h, rfl⟩)

/-- `Organization.Supplier.Readings.exists_list_path`, with any finite type of readings. -/
theorem exists_list_path {Θ D O A : Type*} [Finite O] (g : Θ → D → O) (T : Tree D O A) :
    ∃ S : List D, ∀ θ, ∀ d ∈ T.path g θ, d ∈ S := by
  obtain ⟨S, hf, hS⟩ := exists_finset_positions T
  refine ⟨(hf.image Prod.snd).toFinset.toList, fun θ d hd => ?_⟩
  rw [← play_still_path] at hd
  obtain ⟨p, q, hq⟩ := List.append_of_mem hd
  have := hS (still fun e x => g x e) θ p d ⟨q, by simp [hq]⟩
  simpa using ⟨p, this⟩

/-! ### The sequence law needs the states that the first readings leave

Tests `true` and `false` read one bit each and clear the other.  One reading tells the first bit, and among the pairs
with a given first bit one reading tells the pair; but no number of readings tells the pair. -/

def clearing : Model (Bool × Bool) Bool Bool where
  read e x := if e then x.1 else x.2
  effect e x := if e then (x.1, false) else (false, x.2)

theorem naive_sequence_fails :
    Solvable clearing (fun x (b : Bool) => x.1 = b) id Set.univ 1 Set.univ ∧
    (∀ b, Solvable clearing (fun x (y : Bool × Bool) => x = y) id Set.univ 1 {x | x.1 = b}) ∧
    ∀ n, ¬ Solvable clearing (fun x (y : Bool × Bool) => x = y) id Set.univ n Set.univ := by
  refine ⟨⟨.ask true .done, ⟨trivial, fun _ => trivial⟩, fun x _ => rfl⟩,
    fun b => ⟨.ask false fun c => .done (b, c), ⟨trivial, fun _ => trivial⟩, ?_⟩, fun n => ?_⟩
  · rintro ⟨_, c⟩ rfl; rfl
  · rintro ⟨_ | ⟨e, k⟩, -, hs⟩
    · exact absurd ((hs (false, false) trivial).trans (hs (true, true) trivial).symm) (by decide)
    · cases e
      · exact absurd ((hs (false, false) trivial).trans (hs (true, false) trivial).symm) (by decide)
      · exact absurd ((hs (false, false) trivial).trans (hs (false, true) trivial).symm) (by decide)

#print axioms Solvable.seq
#print axioms exists_common_of_solves
#print axioms partition_iff_finitary_overlapClosed
#print axioms exists_finset_positions
#print axioms naive_sequence_fails
end C3
