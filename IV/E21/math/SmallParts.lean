import CascadeMemory.MinimalFailure.Fit.ClosedConstraints
import CascadeMemory.MinimalFailure.Fit.SeparatedOccurrences

/-!
# A whole record from its small parts

A Helly-type witness size brings a finite non-fitting sub-record down to one of at most `h` rounds; closed and compact
constraints bring a non-fitting record of any size down to a finite one.  Together: when every part of at most `h`
rounds fits, the whole record fits, however many rounds it has.  The half-open example loses both closedness and compactness.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

section
variable {ι P X : Type*} [TopologicalSpace X] {C : P → ι → Set X} {R : Set ι}

theorem setPFits_of_small_parts {p : P} {h : ℕ} (hH : HellyWitness C p h)
    (hcl : ∀ i ∈ R, IsClosed (C p i)) (hcpt : ∀ i ∈ R, IsCompact (C p i))
    (hsmall : ∀ T : Finset ι, (T : Set ι) ⊆ R → T.card ≤ h → PFits C p T) : SetPFits C p R := by
  by_contra hfail
  obtain ⟨S, hSR, hS⟩ := finite_fail_of_isClosed_isCompact hcl hcpt hfail
  obtain ⟨T, hTS, hTc, hT⟩ := hH S hS
  exact hT (hsmall T ((Finset.coe_subset.2 hTS).trans hSR) hTc)

end

section
variable {ι P : Type*} [DecidableEq ι]

theorem separated_setPFits {D : P → ι → Finset ℝ} {p : P} {k : ℕ} {g : ℝ} (hg : 0 < g) (hk : ∀ i, (D p i).card ≤ k)
    (hD : ∀ i, ∀ x ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1), ∀ z ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1),
      z - x < g → Set.Icc x z ⊆ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) {R : Set ι}
    (hsmall : ∀ T : Finset ι, (T : Set ι) ⊆ R → T.card ≤ 2 * k * (⌊2 / g⌋₊ + 1) + 1 →
      PFits (fun p i => ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) p T) :
    SetPFits (fun p i => ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) p R :=
  setPFits_of_small_parts (separated_helly hg hk hD)
    (fun i _ => ((D p i).isCompact_biUnion fun _ _ => isCompact_Icc).isClosed)
    (fun i _ => (D p i).isCompact_biUnion fun _ _ => isCompact_Icc) hsmall

end

end Cascade.MinimalFailure
