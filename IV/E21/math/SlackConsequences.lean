import IV.E21.math.LocalRigidity

/-!
# Counting ambiguous hypotheses and multiply critical rounds

The two counts share a single budget. A and B may be any finite subsets
with the specified properties, so the statement needs no decision procedure
for the existence of two failing parts.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure
open Finset
variable {ι P X : Type*} [DecidableEq ι] {C : P → ι → Set X} {S : Finset ι}

/-- Saturating a single column determines its whole family on this record. -/
theorem least_failure_of_saturated {p : P} {n : ℕ}
    (w : ∃ U ⊆ S, U.card ≤ n ∧ ¬ PFits C p U)
    (sat : n ≤ (crit C p S).card) :
    ∀ T ⊆ S, (¬ PFits C p T) ↔ crit C p S ⊆ T := by
  obtain ⟨U, sub, sz, bad⟩ := w
  have same : U = crit C p S :=
    (eq_of_subset_of_card_le (crit_subset_of_fail sub bad) (sz.trans sat)).symm
  subst U
  exact fun _ sub => ⟨crit_subset_of_fail sub, fun inc ok => bad (ok.mono inc)⟩

private theorem count_le_sum_cost {α : Type*} {A B : Finset α} (sub : A ⊆ B)
    (cost : α → ℕ) (positive : ∀ p ∈ A, 1 ≤ cost p) :
    A.card ≤ ∑ p ∈ B, cost p := by
  calc
    A.card = ∑ _p ∈ A, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ A, cost p := sum_le_sum positive
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _

variable [Fintype P]

/-- Two distinct bounded failures force a loss in a column. Two distinct
critical hypotheses force a loss in a row. These losses add. -/
theorem ambiguity_and_overlap_le_slack (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (h : MinFail C S) (A : Finset P) (B : Finset ι) (sub : B ⊆ S)
    (many : ∀ p ∈ A, ∃ U V : Finset ι,
      U ⊆ S ∧ U.card ≤ hw p ∧ ¬ PFits C p U ∧
      V ⊆ S ∧ V.card ≤ hw p ∧ ¬ PFits C p V ∧ U ≠ V)
    (multi : ∀ r ∈ B, ∃ p q, r ∈ crit C p S ∧ r ∈ crit C q S ∧ p ≠ q) :
    A.card + B.card ≤ (∑ p, hw p) - S.card := by
  rw [← local_slack hw w h]
  apply Nat.add_le_add
  · apply count_le_sum_cost (subset_univ A)
    intro p hp
    obtain ⟨U, V, us, uc, ub, vs, vc, vb, ne⟩ := many p hp
    by_contra! small
    have sat : hw p ≤ (crit C p S).card := by omega
    exact ne ((eq_of_subset_of_card_le (crit_subset_of_fail us ub) (uc.trans sat)).symm.trans
      (eq_of_subset_of_card_le (crit_subset_of_fail vs vb) (vc.trans sat)))
  · apply count_le_sum_cost sub
    intro r hr
    obtain ⟨p, q, hp, hq, ne⟩ := multi r hr
    by_contra! small
    have one : (univ.filter fun t => r ∈ crit C t S).card ≤ 1 := by omega
    exact ne (card_le_one.mp one p (mem_filter.2 ⟨mem_univ _, hp⟩)
      q (mem_filter.2 ⟨mem_univ _, hq⟩))

/-- Every round at equality has one critical hypothesis. -/
theorem local_unique_owner (hw : P → ℕ)
    (w : ∀ p, ∃ T ⊆ S, T.card ≤ hw p ∧ ¬ PFits C p T)
    (h : MinFail C S) (he : S.card = ∑ p, hw p) (r : ι) (hr : r ∈ S) :
    ∃! p, r ∈ crit C p S := by
  obtain ⟨p, _, hp⟩ := mem_biUnion.1 (subset_biUnion_crit h hr)
  refine ⟨p, hp, fun q hq => ?_⟩
  by_contra ne
  have small := ambiguity_and_overlap_le_slack hw w h ∅ {r} (singleton_subset_iff.2 hr)
    (by simp) (by simpa using (show ∃ a b, r ∈ crit C a S ∧ r ∈ crit C b S ∧ a ≠ b from
      ⟨q, p, hq, hp, ne⟩))
  simp [← he] at small

theorem recover_unique_failure_of_sum_eq (hw : P → ℕ)
    (hH : ∀ p, HellyWitness C p (hw p)) (h : MinFail C S)
    (he : S.card = ∑ p, hw p) (p : P) :
    ∃! T : Finset ι, T ⊆ S ∧ T.card ≤ hw p ∧ ¬ PFits C p T :=
  local_unique_failure hw (fun q => hH q S (fun f => h.1 ⟨q, f⟩)) h he p

end Cascade.MinimalFailure
