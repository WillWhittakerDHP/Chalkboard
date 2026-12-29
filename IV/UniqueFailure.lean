import CascadeMemory.MinimalFailure.Fit.Offsets

/-!
# Rigidity at the sum of the individual witness sizes

Every hypothesis in an extremal minimal failure has a unique failing part
within its own budget. Outside equality there can be several such parts.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure
open Finset

variable {ι P X : Type*} [DecidableEq ι]

theorem unique_failure_of_sum_eq [Fintype P] {C : P → ι → Set X} {S : Finset ι}
    (hw : P → ℕ) (hH : ∀ p, HellyWitness C p (hw p))
    (h : MinFail C S) (he : S.card = ∑ p, hw p) (p : P) :
    ∃! T : Finset ι, T ⊆ S ∧ T.card ≤ hw p ∧ ¬ PFits C p T := by
  have lower : hw p ≤ (crit C p S).card := by
    by_contra! lt
    have small : (∑ q, (crit C q S).card) < ∑ q, hw q :=
      sum_lt_sum (fun q _ => crit_card_le_of_helly (hH q) S) ⟨p, mem_univ _, lt⟩
    exact (lt_irrefl S.card) ((lt_of_le_of_lt (card_le_sum_crit h) small).trans_eq he.symm)
  have fixed : ∀ U : Finset ι, U ⊆ S → U.card ≤ hw p → ¬ PFits C p U → crit C p S = U :=
    fun _ sub sz bad => eq_of_subset_of_card_le (crit_subset_of_fail sub bad) (sz.trans lower)
  obtain ⟨T, sub, sz, bad⟩ := hH p S fun hs => h.1 ⟨p, hs⟩
  refine ⟨T, ⟨sub, sz, bad⟩, ?_⟩
  rintro U ⟨u, s, b⟩
  exact (fixed U u s b).symm.trans (fixed T sub sz bad)

theorem tol_unique_pair [Fintype P] (d : ι → P → ℝ) {S : Finset ι}
    (h : MinFail (tolC d) S) (he : S.card = 2 * Fintype.card P) (p : P) :
    ∃! T : Finset ι, T ⊆ S ∧ T.card ≤ 2 ∧ ¬ PFits (tolC d) p T := by
  exact unique_failure_of_sum_eq (fun _ => 2)
    (fun q => by simpa using convex_helly (C := tolC d) (p := q) fun _ => convex_Icc _ _)
    h (by simpa [mul_comm] using he) p

omit [DecidableEq ι] in
theorem tol_helly_iff_of_failure (d : ι → P → ℝ) {S : Finset ι}
    (h : ¬ Fits (tolC d) S) (p : P) (n : ℕ) :
    HellyWitness (tolC d) p n ↔ 2 ≤ n := by
  constructor
  · intro hw
    obtain ⟨T, _, tc, fail⟩ := hw S fun hs => h ⟨p,hs⟩
    by_contra! hn
    have small : T.card ≤ 1 := by omega
    apply fail
    apply (tol_pfits_iff d p T).2
    intro i hi j hj
    obtain rfl := Finset.card_le_one.mp small i hi j hj
    linarith
  · intro hn T fail
    have two : HellyWitness (tolC d) p 2 := by
      simpa using convex_helly (C := tolC d) (p := p) fun _ => convex_Icc _ _
    obtain ⟨U, sub, bound, bad⟩ := two T fail
    exact ⟨U, sub, bound.trans hn, bad⟩

end Cascade.MinimalFailure
