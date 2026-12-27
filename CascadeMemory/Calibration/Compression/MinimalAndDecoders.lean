import CascadeMemory.Family.UpperSets.MinimalMembers
import CascadeMemory.Support.Comparisons.Menus
import Mathlib.Logic.Function.Basic

/-!
# Compressions that hold, and what each needs

Calibration copy, not corpus material.

* `agree_iff_minimal_of_isLowerSet` of the corpus (`Support.Comparisons.Menus`) is a case of
  `forall_mem_iff_iff_minimal` (`agree_iff_minimal`).  The general theorem reaches cases the special one does not
  (`beyond_finite`), and without well-foundedness it is false (`integers`).
* A reading that is constant on the fibres of an observation has a decoder.  On all outcomes one needs an answer to
  give where nothing was observed (`no_decoder`).  On the outcomes that occur none is needed (`exists_decoder_range`).
-/

set_option autoImplicit false

namespace Calibration.Compression.Minimal
open Cascade.Family.UpperSets.MinimalMembers

theorem agree_iff_minimal {X : Type} [PartialOrder X] {M U V : Set X} (hM : IsLowerSet M)
    (hf : ∀ K ∈ M, (Set.Iic K).Finite) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ K ∈ M, (K ∈ U ↔ K ∈ V)) ↔ ∀ K ∈ M, (Minimal (· ∈ U) K ↔ Minimal (· ∈ V) K) := by
  refine forall_mem_iff_iff_minimal hM ?_ hU hV
  rw [Set.wellFoundedOn_iff_no_descending_seq]
  intro f hf'
  have h0 : ∀ n, f n ∈ Set.Iic (f 0) := fun n => (f.map_rel_iff (a := n) (b := 0)).2 |> fun h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    exacts [le_rfl, (h hn).le]
  exact Set.infinite_of_injective_forall_mem f.injective h0 (hf _ (hf' 0))

/-- The hypothesis of the special theorem fails at `⊤`, and the general theorem applies. -/
theorem beyond_finite : ¬ (Set.Iic (⊤ : ℕ∞)).Finite ∧ ∀ U V : Set ℕ∞, IsUpperSet U → IsUpperSet V →
    ((∀ x, x ∈ U ↔ x ∈ V) ↔ ∀ x, Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) := by
  refine ⟨fun h => ?_, fun U V hU hV => ?_⟩
  · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℕ∞)) Nat.cast_injective (fun _ => Set.mem_Iic.2 le_top) h
  · simpa using forall_mem_iff_iff_minimal (M := Set.univ) isLowerSet_univ
      (Set.wellFoundedOn_univ.2 (wellFounded_lt (α := ℕ∞))) hU hV

/-- Two upper sets of integers with the same minimal members, namely none. -/
theorem integers : IsUpperSet (Set.univ : Set ℤ) ∧ IsUpperSet (∅ : Set ℤ) ∧
    (∀ x : ℤ, Minimal (· ∈ (Set.univ : Set ℤ)) x ↔ Minimal (· ∈ (∅ : Set ℤ)) x) ∧
      ¬ ∀ x : ℤ, x ∈ (Set.univ : Set ℤ) ↔ x ∈ (∅ : Set ℤ) := by
  refine ⟨isUpperSet_univ, isUpperSet_empty, fun x => iff_of_false (fun h => ?_) (fun h => h.1), fun h => (h 0).1 trivial⟩
  have := h.2 (y := x - 1) trivial (by simp)
  simp at this

theorem exists_decoder_range {X O A : Type} (obs : X → O) (f : X → A) :
    (∀ x x', obs x = obs x' → f x = f x') ↔ ∃ d : Set.range obs → A, ∀ x, f x = d ⟨obs x, x, rfl⟩ := by
  constructor
  · intro h
    exact ⟨fun o => f o.2.choose, fun x => h _ _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, obs y = obs x)).symm⟩
  · rintro ⟨d, hd⟩ x x' e
    rw [hd, hd]
    congr 1
    exact Subtype.ext e

theorem no_decoder : ∃ (obs : Empty → Unit) (f : Empty → Empty), (∀ x x', obs x = obs x' → f x = f x') ∧
    ¬ ∃ d : Unit → Empty, ∀ x, f x = d (obs x) :=
  ⟨nofun, nofun, nofun, fun ⟨d, _⟩ => (d ()).elim⟩

/-- Off the outcomes that occur the only obstacle is an empty answer type. -/
theorem exists_decoder_iff {X O A : Type} (obs : X → O) (f : X → A) :
    (∃ d : O → A, ∀ x, f x = d (obs x)) ↔
      (∀ x x', obs x = obs x' → f x = f x') ∧ ((∀ o, ∃ x, obs x = o) ∨ Nonempty A) := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨fun x x' e => by rw [hd, hd, e], ?_⟩
    by_cases h : Nonempty A
    · exact .inr h
    · exact .inl fun o => (h ⟨d o⟩).elim
  · rintro ⟨h, hs | ⟨⟨a⟩⟩⟩
    · exact ⟨fun o => f (hs o).choose, fun x => h _ _ (hs (obs x)).choose_spec.symm⟩
    · refine ⟨fun o => if ho : ∃ x, obs x = o then f ho.choose else a, fun x => ?_⟩
      have ho : ∃ y, obs y = obs x := ⟨x, rfl⟩
      simp only [dite_eq_left ho]
      exact h _ _ ho.choose_spec.symm

#print axioms agree_iff_minimal
#print axioms beyond_finite
#print axioms integers
#print axioms exists_decoder_iff
#print axioms no_decoder

end Calibration.Compression.Minimal
