import Reduction
import CascadeMemory.Organization.Containment.AcceptedCovers
import CascadeMemory.Ground.Signals.Derivability

/-!
# Two more users
Kept apart because the shared build has no object file for these two corpus modules; `ov/` holds them, compiled
unchanged.  Check with `EXTRA=<this directory>/ov leanv MoreUsers.lean`.
-/

set_option autoImplicit false

namespace C2

/-! ## 7. Entailment between unions of names (`Organization.Containment.AcceptedCovers`) -/

section Covers
open Cascade.Organization.Containment
universe u
variable {G : Type u} [Preorder G]

/-- A name on the left of an accepted cover is reduced to the names on the right. -/
def covers (Φ : Set (Set G × Set G)) : Red G := fun g U => ∃ φ ∈ Φ, g ∈ φ.1 ∧ U = φ.2

theorem coverDerives_iff_cov (Φ : Set (Set G × Set G)) (R : Set G) (g : G) :
    CoverDerives Φ R g ↔ Cov (withDown (covers Φ)) R g := by
  constructor
  · intro h
    induction h with
    | base h => exact .done h
    | down hgh _ ih => exact ih.down hgh
    | cover hφ _ hg ih => exact .step _ (.inl ⟨_, hφ, hg, rfl⟩) ih
  · intro h
    induction h with
    | done h => exact .base h
    | step U hU _ ih =>
      rcases hU with ⟨φ, hφ, hg, rfl⟩ | ⟨t, ht, rfl⟩
      · exact .cover hφ ih hg
      · exact .down ht (ih t rfl)

/-- Recovers `isGreatest_not_coverDerives`. -/
theorem isGreatest_not_coverDerives' (Φ : Set (Set G × Set G)) (R : Set G) :
    IsGreatest {S | Respects Φ S ∧ Disjoint S R} {g | ¬ CoverDerives Φ R g} := by
  have e (S : Set G) : Trap (withDown (covers Φ)) R S ↔ Respects Φ S ∧ Disjoint S R := by
    constructor
    · refine fun ⟨hd, h⟩ => ⟨⟨fun g k hgk hg => ?_, fun φ hφ ⟨g, hg, hgφ⟩ => ?_⟩, hd⟩
      · obtain ⟨_, rfl, hk⟩ := h g hg {k} (.inr ⟨k, hgk, rfl⟩)
        exact hk
      · exact (h g hg _ (.inl ⟨φ, hφ, hgφ, rfl⟩)).mono (Set.inter_comm _ _).subset
    · rintro ⟨⟨hu, h⟩, hd⟩
      refine ⟨hd, fun g hg U hU => ?_⟩
      rcases hU with ⟨φ, hφ, hgφ, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (h φ hφ ⟨g, hg, hgφ⟩).mono (Set.inter_comm _ _).subset
      · exact ⟨t, rfl, hu ht hg⟩
  simp only [coverDerives_iff_cov, ← e]
  exact isGreatest_trap _ R

/-- New for that module: when what is entailed by two right sides is entailed by the names below both. -/
theorem coverDerives_meet_iff (Φ : Set (Set G × Set G)) :
    (∀ R R' : Set G, IsLowerSet R → IsLowerSet R' → ∀ g, CoverDerives Φ R g → CoverDerives Φ R' g →
      CoverDerives Φ (R ∩ R') g) ↔
    ∀ φ ∈ Φ, ∀ g ∈ φ.1, ∀ h ≤ g, CoverDerives Φ {k | k ≤ h ∧ ∃ r ∈ φ.2, k ≤ r} h := by
  simp only [coverDerives_iff_cov, conjunction_iff]
  exact ⟨fun H φ hφ g hg h hh => H g _ ⟨φ, hφ, hg, rfl⟩ h hh,
    fun H g U ⟨φ, hφ, hg, e⟩ h hh => e ▸ H φ hφ g hg h hh⟩

end Covers

/-! ## 8. Statuses established without assuming them (`Ground.Signals`) -/

section Signals
open Cascade.Ground.Signals
variable {ι : Type*} (F : Set ι → Set ι) (X : Set ι)

/-- A status is reduced to the statuses that force it. -/
def forces : Red ι := fun i V => Forced F X Vᶜ i

theorem derivable_iff_cov {q : ι} : Derivable F X q ↔ Cov (forces F X) ∅ q := by
  constructor
  · intro h
    induction h with
    | step i U hf _ ih => exact .step Uᶜ (by rwa [forces, compl_compl]) ih
  · intro h
    induction h with
    | done h => exact h.elim
    | step U hU _ ih => exact .step _ Uᶜ hU fun j hj => ih j (not_not.1 hj)

/-- Recovers `grounded_iff_derivable`. -/
theorem grounded_iff_derivable' {q : ι} : Grounded F X q ↔ Derivable F X q := by
  rw [derivable_iff_cov, ← not_iff_not, not_cov_iff]
  simp only [Grounded, not_forall, not_exists, not_and]
  refine exists_congr fun U => ⟨fun ⟨hq, h⟩ => ⟨hq, Set.disjoint_empty _, fun i hi V hV => ?_⟩,
    fun ⟨hq, _, h⟩ => ⟨hq, fun i hi hf => ?_⟩⟩
  · by_contra hn
    exact h i hi fun Y hY => hV Y fun j hj => hY j fun hjU => hn ⟨j, not_not.1 hj, hjU⟩
  · obtain ⟨j, hj, hjU⟩ := h i hi Uᶜ (by rwa [forces, compl_compl])
    exact hj hjU

end Signals

end C2

#print axioms C2.isGreatest_not_coverDerives'
#print axioms C2.coverDerives_meet_iff
#print axioms C2.grounded_iff_derivable'
