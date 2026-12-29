import CascadeMemory.MinimalFailure.Fit.Offsets

/-!
# Challenge to `IV/UniqueFailure.lean`

* The lower bound on a Helly-type witness size is not about tolerance: where every constraint is nonempty, a hypothesis
  that fails on some record has no witness size below two (`two_le_of_hellyWitness`).  For tolerance this gives the
  exact condition, with no failing record assumed (`tol_hellyWitness_iff`).
* At the sum of the witness sizes, a minimal failure is partitioned by its critical sets: each has exactly its
  hypothesis's witness size, and each round is critical for exactly one hypothesis (`crit_partition_of_sum_eq`).
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure
open Finset

variable {ι P X : Type*}

theorem two_le_of_hellyWitness [Nonempty X] {C : P → ι → Set X} {p : P} {n : ℕ}
    (ne : ∀ i, (C p i).Nonempty) (hw : HellyWitness C p n) {S : Finset ι} (hS : ¬ PFits C p S) : 2 ≤ n := by
  obtain ⟨T, -, tc, fail⟩ := hw S hS
  by_contra! hn
  apply fail
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨Classical.arbitrary X, by simp⟩
  · obtain ⟨x, hx⟩ := ne i
    exact ⟨x, fun j hj => Finset.card_le_one.1 (by omega) i hi j hj ▸ hx⟩

theorem tol_hellyWitness_iff (d : ι → P → ℝ) (p : P) (n : ℕ) :
    HellyWitness (tolC d) p n ↔ 2 ≤ n ∨ ∀ T : Finset ι, PFits (tolC d) p T := by
  constructor
  · intro hw
    by_contra! hn
    obtain ⟨hn, T, hT⟩ := hn
    exact absurd (two_le_of_hellyWitness (fun i => ⟨d i p, by simp [tolC]⟩) hw hT) (by omega)
  · rintro (hn | all) T fail
    · have two : HellyWitness (tolC d) p 2 := by
        simpa using convex_helly (C := tolC d) (p := p) fun _ => convex_Icc _ _
      obtain ⟨U, sub, bound, bad⟩ := two T fail
      exact ⟨U, sub, bound.trans hn, bad⟩
    · exact absurd (all T) fail

variable [DecidableEq ι]

theorem crit_partition_of_sum_eq [Fintype P] {C : P → ι → Set X} {S : Finset ι}
    (hw : P → ℕ) (hH : ∀ p, HellyWitness C p (hw p)) (h : MinFail C S) (he : S.card = ∑ p, hw p) :
    (∀ p, (crit C p S).card = hw p) ∧ ∀ r ∈ S, ∃! p, r ∈ crit C p S := by
  classical
  have hle : ∀ p, (crit C p S).card ≤ hw p := fun p => crit_card_le_of_helly (hH p) S
  have hsum : ∑ p, (crit C p S).card = ∑ p, hw p :=
    le_antisymm (sum_le_sum fun p _ => hle p) (he.symm.le.trans (card_le_sum_crit h))
  refine ⟨fun p => (sum_eq_sum_iff_of_le fun p _ => hle p).1 hsum p (mem_univ p), ?_⟩
  have dc : ∑ p, (crit C p S).card = ∑ r ∈ S, (univ.filter fun p => r ∈ crit C p S).card := by
    have e : ∀ p, crit C p S = S.filter fun r => r ∈ crit C p S := fun p => by
      ext r
      simp only [mem_filter, iff_and_self]
      exact fun hr => (mem_crit.1 hr).1
    calc ∑ p, (crit C p S).card = ∑ p, (S.filter fun r => r ∈ crit C p S).card :=
          sum_congr rfl fun p _ => congrArg card (e p)
      _ = ∑ r ∈ S, (univ.filter fun p => r ∈ crit C p S).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p r => r ∈ crit C p S)
  have one : ∀ r ∈ S, 1 ≤ (univ.filter fun p => r ∈ crit C p S).card := fun r hr => by
    obtain ⟨p, -, hp⟩ := mem_biUnion.1 (subset_biUnion_crit h hr)
    exact card_pos.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  have tot : ∑ _r ∈ S, 1 = ∑ r ∈ S, (univ.filter fun p => r ∈ crit C p S).card := by
    rw [← dc, hsum, ← he, sum_const, smul_eq_mul, mul_one]
  intro r hr
  obtain ⟨p, hp⟩ := card_eq_one.1 ((sum_eq_sum_iff_of_le one).1 tot r hr).symm
  have key : ∀ q, r ∈ crit C q S ↔ q = p := fun q => by
    rw [← mem_singleton, ← hp, mem_filter]; simp
  exact ⟨p, (key p).2 rfl, fun q hq => (key q).1 hq⟩

end Cascade.MinimalFailure
