import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# When small failures certify minimality

For each hypothesis pick a failing part within its witness budget.
One such selection may cover the record by accident. If every selection
does, deleting any round must restore a fit. No sum, equality case or
finiteness of the hypothesis space is needed.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P X : Type*} [DecidableEq ι] {C : P → ι → Set X} {S : Finset ι}

theorem mem_crit_iff_all_small_failures {p : P} {n : ℕ} (hH : HellyWitness C p n)
    (bad : ¬ PFits C p S) {r : ι} (hr : r ∈ S) :
    r ∈ crit C p S ↔ ∀ T ⊆ S, T.card ≤ n → ¬ PFits C p T → r ∈ T := by
  constructor
  · exact fun h _ sub _ fail => crit_subset_of_fail sub fail h
  · intro all
    refine mem_crit.2 ⟨hr, bad, ?_⟩
    by_contra fail
    obtain ⟨T, sub, size, h⟩ := hH (S.erase r) fail
    exact notMem_erase r S (sub (all T (sub.trans (erase_subset _ _)) size h))

theorem minFail_iff_every_choice_covers (hw : P → ℕ)
    (hH : ∀ p, HellyWitness C p (hw p)) (bad : ¬ Fits C S) :
    MinFail C S ↔ ∀ T : P → Finset ι,
      (∀ p, T p ⊆ S ∧ (T p).card ≤ hw p ∧ ¬ PFits C p (T p)) →
      ∀ r ∈ S, ∃ p, r ∈ T p := by
  constructor
  · intro h T ok r hr
    obtain ⟨p, fits⟩ := h.2 r hr
    exact ⟨p, crit_subset_of_fail (ok p).1 (ok p).2.2
      (mem_crit.2 ⟨hr, fun f => bad ⟨p, f⟩, fits⟩)⟩
  · intro cover
    refine ⟨bad, fun r hr => ?_⟩
    by_contra fail
    choose T sub size h using fun p => hH p (S.erase r) fun f => fail ⟨p, f⟩
    obtain ⟨p, hit⟩ := cover T
      (fun p => ⟨(sub p).trans (erase_subset _ _), size p, h p⟩) r hr
    exact notMem_erase r S (sub p hit)

end Cascade.MinimalFailure
