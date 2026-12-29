import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# Local witnesses and the slack in the sum bound

Only a failing part of the given record is required for each hypothesis.
The failure criterion at equality concerns every subset of the record.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure
open Finset

variable {ι P X : Type*} [DecidableEq ι] {C : P → ι → Set X} {S : Finset ι}

theorem crit_le_of_local {p : P} {n : ℕ}
    (w : ∃ T ⊆ S, T.card ≤ n ∧ ¬ PFits C p T) :
    (crit C p S).card ≤ n := by
  obtain ⟨T, sub, sz, bad⟩ := w
  exact (card_le_card (crit_subset_of_fail sub bad)).trans sz

omit [DecidableEq ι] in
theorem two_le_of_local [Nonempty X] {p : P} {n : ℕ}
    (ne : ∀ i ∈ S, (C p i).Nonempty)
    (w : ∃ T ⊆ S, T.card ≤ n ∧ ¬ PFits C p T) : 2 ≤ n := by
  obtain ⟨T, sub, sz, bad⟩ := w
  by_contra! hn
  apply bad
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨Classical.arbitrary X, by simp⟩
  · obtain ⟨x, hx⟩ := ne i (sub hi)
    exact ⟨x, fun j hj => Finset.card_le_one.1 (by omega) i hi j hj ▸ hx⟩

variable [Fintype P]

/-- At saturation, the critical set is the least failing part, even among parts
larger than the budget. There is no assumption on records outside S. -/
theorem local_rigidity (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (h : MinFail C S) (he : S.card = ∑ p, hw p) (p : P) :
    (crit C p S).card = hw p ∧ ∀ T ⊆ S, (¬ PFits C p T) ↔ crit C p S ⊆ T := by
  have le : ∀ q, (crit C q S).card ≤ hw q := fun q => crit_le_of_local (w q)
  have e : ∑ q, (crit C q S).card = ∑ q, hw q :=
    le_antisymm (sum_le_sum fun q _ => le q) (he.symm.le.trans (card_le_sum_crit h))
  have sz := (sum_eq_sum_iff_of_le fun q _ => le q).1 e p (mem_univ p)
  obtain ⟨U, sub, bound, bad⟩ := w p
  have same : U = crit C p S :=
    (eq_of_subset_of_card_le (crit_subset_of_fail sub bad) (bound.trans sz.ge)).symm
  subst U
  exact ⟨sz, fun _ hT => ⟨crit_subset_of_fail hT, fun inc fits => bad (fits.mono inc)⟩⟩

/-- Recover uniqueness of the bounded failure without a global Helly premise. -/
theorem local_unique_failure (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (h : MinFail C S) (he : S.card = ∑ p, hw p) (p : P) :
    ∃! T : Finset ι, T ⊆ S ∧ T.card ≤ hw p ∧ ¬ PFits C p T := by
  obtain ⟨sz, iffT⟩ := local_rigidity hw w h he p
  have sub : crit C p S ⊆ S := fun _ hr => (mem_crit.1 hr).1
  refine ⟨crit C p S, ⟨sub, sz.le, (iffT _ sub).2 (Subset.refl _)⟩, ?_⟩
  rintro U ⟨hs, hu, bad⟩
  exact (eq_of_subset_of_card_le ((iffT U hs).1 bad) (hu.trans sz.ge)).symm

/-- In the equality case a local converse works with all the failures on S.
The generators cover S. Their total size forces disjointness. -/
theorem local_minimal_iff (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (he : S.card = ∑ p, hw p) :
    MinFail C S ↔ ∃ U : P → Finset ι,
      (∀ p, U p ⊆ S ∧ (U p).card = hw p ∧ ∀ T ⊆ S, (¬ PFits C p T) ↔ U p ⊆ T) ∧
      ∀ r ∈ S, ∃ p, r ∈ U p := by
  constructor
  · intro h
    refine ⟨fun p => crit C p S, fun p => ⟨fun _ hr => (mem_crit.1 hr).1,
      local_rigidity hw w h he p⟩, fun r hr => ?_⟩
    obtain ⟨p, _, hp⟩ := mem_biUnion.1 (subset_biUnion_crit h hr)
    exact ⟨p, hp⟩
  · rintro ⟨U, parts, cover⟩
    constructor
    · rintro ⟨p, hp⟩
      exact ((parts p).2.2 S (Subset.refl _)).2 (parts p).1 hp
    · intro r hr
      obtain ⟨p, hit⟩ := cover r hr
      refine ⟨p, ?_⟩
      by_contra bad
      exact notMem_erase r S (((parts p).2.2 _ (erase_subset _ _)).1 bad hit)

/-- Count critical incidences by hypothesis and by round. The unused budget
and the extra hypotheses per round account for the entire difference. -/
theorem local_slack (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (h : MinFail C S) :
    (∑ p, (hw p - (crit C p S).card)) +
      (∑ r ∈ S, ((univ.filter fun p => r ∈ crit C p S).card - 1)) =
        (∑ p, hw p) - S.card := by
  have cols : (∑ p, (hw p - (crit C p S).card)) + (∑ p, (crit C p S).card) = ∑ p, hw p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => Nat.sub_add_cancel (crit_le_of_local (w p))
  have count : ∑ p, (crit C p S).card = ∑ r ∈ S, (univ.filter fun p => r ∈ crit C p S).card := by
    calc
      _ = ∑ p, (S.filter fun r => r ∈ crit C p S).card := by
        refine sum_congr rfl fun p _ => congrArg card ?_
        ext r
        exact ⟨fun hr => mem_filter.2 ⟨(mem_crit.1 hr).1, hr⟩, fun hr => (mem_filter.1 hr).2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p r => r ∈ crit C p S)
  have rows : (∑ r ∈ S, ((univ.filter fun p => r ∈ crit C p S).card - 1)) + (∑ _r ∈ S, 1) =
      ∑ r ∈ S, (univ.filter fun p => r ∈ crit C p S).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr => Nat.sub_add_cancel ?_
    obtain ⟨p, hpu, hp⟩ := mem_biUnion.1 (subset_biUnion_crit h hr)
    exact card_pos.2 ⟨p, mem_filter.2 ⟨hpu, hp⟩⟩
  rw [sum_const, smul_eq_mul, mul_one] at rows
  rw [← cols, count, ← rows, ← add_assoc, Nat.add_sub_cancel]

end Cascade.MinimalFailure
