import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# The precise role of smaller records in the cover test

It suffices to look for bounded witnesses on those one-round deletions
which still fail simultaneously. Existence of witnesses just on the
original record does not suffice, even when their budgets sum to its size.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure
open Finset
variable {ι P X : Type*} [DecidableEq ι] {C : P → ι → Set X} {S : Finset ι}

/-- The reverse implication needs bounded witnesses only for a deletion
which still fits no hypothesis. No finiteness assumption on P is needed. -/
theorem minFail_iff_cover_of_failing_deletions (hw : P → ℕ)
    (bad : ¬ Fits C S)
    (onDel : ∀ r ∈ S, ¬ Fits C (S.erase r) →
      ∀ p, ∃ U ⊆ S.erase r, U.card ≤ hw p ∧ ¬ PFits C p U) :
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
    choose T sub size h using onDel r hr fail
    obtain ⟨p, hit⟩ := cover T
      (fun p => ⟨(sub p).trans (erase_subset _ _), size p, h p⟩) r hr
    exact notMem_erase r S (sub p hit)

namespace ThreeRounds

/-- Both hypotheses require different Boolean parameters at 1 and 2.
Round 0 is impossible for false and unrestricted for true. -/
def constraints (p : Bool) (i : Fin 3) : Set Bool :=
  {x | (p = true ∨ i ≠ 0) ∧ (i ≠ 1 ∨ x = false) ∧ (i ≠ 2 ∨ x = true)}

def budget (p : Bool) : ℕ := if p then 2 else 1
def part (p : Bool) : Finset (Fin 3) := if p then {1, 2} else {0}

private theorem only_part : ∀ p (U : Finset (Fin 3)),
    (U.card ≤ budget p ∧ ¬ PFits constraints p U) ↔ U = part p := by
  simp only [PFits, constraints, Set.mem_ofPred_eq]
  decide

private theorem no_fit_12 : ¬ Fits constraints {1, 2} := by
  simp only [Fits, PFits, constraints, Set.mem_ofPred_eq]
  decide

/-- The unique bounded choice partitions the three rounds at equality.
Deleting 0 still leaves a failure for every hypothesis. -/
theorem counterexample :
    (univ : Finset (Fin 3)).card = ∑ p, budget p ∧
    (∀ p, ∃ U ⊆ (univ : Finset (Fin 3)), U.card ≤ budget p ∧ ¬ PFits constraints p U) ∧
    (∀ T : Bool → Finset (Fin 3),
      (∀ p, T p ⊆ univ ∧ (T p).card ≤ budget p ∧ ¬ PFits constraints p (T p)) →
      ∀ r ∈ (univ : Finset (Fin 3)), ∃! p, r ∈ T p) ∧
    ¬ Fits constraints univ ∧ ¬ MinFail constraints univ := by
  have del : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  refine ⟨by decide, fun p => ⟨part p, subset_univ _, (only_part p _).2 rfl⟩, ?_, ?_, ?_⟩
  · intro T ok
    have ht : T = part := funext fun p => (only_part p _).1 (ok p).2
    rw [ht]
    simp only [ExistsUnique]
    decide
  · rintro ⟨p, hp⟩
    exact no_fit_12 ⟨p, hp.mono (subset_univ _)⟩
  · intro minfail
    exact no_fit_12 (del ▸ minfail.2 0 (mem_univ _))

end ThreeRounds
end Cascade.MinimalFailure
