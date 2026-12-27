import CascadeMemory.Organization.Supplier.Readings
import CascadeMemory.State.Present.UnrecordedBearers
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Countable.Basic

/-!
# The glued-organization theorems, from the readings theorem

Calibration copy, not corpus material.  `VisitedRecords.lean` (blob `ce6efac9eb`, 619 lines, 25 December 2026) proves
three theorems by gluing one organization per bearer along the named wholes.  Here the same three statements, each with a
lower bound `N` on the number of blobs that the originals lack, follow from
`Cascade.Organization.Supplier.Readings.exists_fits_iff_not_conflict`.  The gluing is not used.

`fits_at_iff` is the step between them.  The corpus result `UnrecordedBearers.unrecorded_bearers_iff` lets the bearers be
chosen.  Any injective choice does, so distinct bearers can also be prescribed.
-/

set_option autoImplicit false

namespace Calibration.B075.VisitedRecords
open Cascade Cascade.Reference Cascade.Organization.Supplier.Realization
open Cascade.Organization.Supplier.Readings (Conflict exists_fits_iff_not_conflict not_conflict_of_fits Excludes)
open Cascade.State.Present.UnrecordedBearers (atB conflict_atB)

/-- At prescribed distinct bearers. -/
theorem fits_at_iff {ι : Type} [Finite ι] {β : ι → ℕ} (hβ : Function.Injective β) (r : ι → List (Key × Bool)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ i, Organization.Supplier.Readings.Fits O.atoms (atB (β i) (r i))) ↔
      (∀ i, ¬ Conflict (atB 0 (r i))) ∧ ∀ i j X c, (.member X, true) ∈ r i → (.inComponent X c, true) ∉ r j := by
  constructor
  · rintro ⟨O, hO, -, h⟩
    have law := organizational_atoms hO
    refine ⟨fun i => (conflict_atB (β i) 0 _).not.1 (not_conflict_of_fits law (h i)), fun i j X c hm hc => ?_⟩
    exact (law.components X ⟨c, β j, (h j _ (List.mem_map.2 ⟨_, hc, rfl⟩)).2 rfl⟩ (β i)).1
      ((h i _ (List.mem_map.2 ⟨_, hm, rfl⟩)).2 rfl)
  · rintro ⟨hloc, hno⟩
    have := Fintype.ofFinite ι
    let R := Finset.univ.toList.flatMap fun i => atB (β i) (r i)
    have mem : ∀ {e}, e ∈ R → ∃ i, e.1.2 = β i ∧ e ∈ atB (β i) (r i) ∧ (e.1.1, e.2) ∈ r i := fun he => by
      obtain ⟨i, -, he⟩ := List.mem_flatMap.1 he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact ⟨i, rfl, he, hx⟩
    obtain ⟨O, hO, hN, hf⟩ := (exists_fits_iff_not_conflict R N).2 <| by
      rintro (⟨e, he, e', he', ht, hq, hE⟩ | ⟨⟨⟨k, _⟩, v⟩, he, ⟨⟨k', _⟩, v'⟩, he', ⟨ht, ht'⟩, hX⟩ |
        ⟨e, he, e', he', e'', he'', ht, hq, hC⟩)
      · obtain ⟨i, h1, h2, -⟩ := mem he
        obtain ⟨j, h1', h2', -⟩ := mem he'
        obtain rfl : i = j := hβ (h1.symm.trans (hq.trans h1'))
        exact (conflict_atB _ (β i) _).not.1 (hloc i) (.inl ⟨e, h2, e', h2', ht, hq, hE⟩)
      · obtain ⟨i, -, -, h3⟩ := mem he
        obtain ⟨j, -, -, h3'⟩ := mem he'
        subst ht; subst ht'
        cases k <;> cases k' <;> simp only [Excludes] at hX <;> subst hX
        exacts [hno _ _ _ _ h3 h3', hno _ _ _ _ h3' h3]
      · obtain ⟨i, h1, h2, -⟩ := mem he
        obtain ⟨j, h1', h2', -⟩ := mem he'
        obtain ⟨l, h1'', h2'', -⟩ := mem he''
        obtain rfl : i = j := hβ (h1.symm.trans (hq.1.trans h1'))
        obtain rfl : i = l := hβ (h1.symm.trans (hq.2.trans h1''))
        exact (conflict_atB _ (β i) _).not.1 (hloc i) (.inr (.inr ⟨e, h2, e', h2', e'', h2'', ht, hq, hC⟩))
    exact ⟨O, hO, hN, fun i e he => hf e (List.mem_flatMap.2 ⟨i, by simp, he⟩)⟩

/-- The original's `Fits`: at `b` the relations in `pos` hold and those in `neg` fail. -/
def Fits (O : Org) (b : ℕ) (pos neg : Set Key) : Prop :=
  (∀ k ∈ pos, O.atoms.holds k b) ∧ ∀ k ∈ neg, ¬ O.atoms.holds k b

/-- Sets of answers as a list of readings: positive and negative answers in one encoding. -/
theorem exists_list {pos neg : Set Key} (hf : (pos ∪ neg).Finite) : ∃ l : List (Key × Bool),
    (∀ k, (k, true) ∈ l ↔ k ∈ pos) ∧ ∀ (O : Org) (b : ℕ),
      Organization.Supplier.Readings.Fits O.atoms (atB b l) ↔ Fits O b pos neg := by
  classical
  have hp := (hf.subset Set.subset_union_left).toFinset
  let P := (hf.subset Set.subset_union_left).toFinset.toList
  let Q := (hf.subset Set.subset_union_right).toFinset.toList
  refine ⟨P.map (·, true) ++ Q.map (·, false), fun k => by simp [P, Q], fun O b => ?_⟩
  simp only [Organization.Supplier.Readings.Fits, atB, List.map_append, List.map_map, List.forall_mem_append,
    List.forall_mem_map, Function.comp, P, Q, Finset.mem_toList, Set.Finite.mem_toFinset, iff_true, Fits,
    Bool.false_eq_true, iff_false]

variable {ι : Type} {pos neg : ι → Set Key}

theorem exists_org_iff [Finite ι] {β : ι → ℕ} (hβ : Function.Injective β) (hf : ∀ i, (pos i ∪ neg i).Finite) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ i, Fits O (β i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b, Fits O b (pos i) (neg i)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  choose r hr hfit using fun i => exists_list (hf i)
  have h := fits_at_iff hβ r N
  simp only [hr, hfit] at h
  rw [h]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  rw [← exists_fits_iff_not_conflict _ 0]
  constructor
  · rintro ⟨O, hO, -, h⟩
    exact ⟨O, hO, 0, (hfit i O 0).1 h⟩
  · rintro ⟨O, hO, b, h⟩
    exact (exists_fits_iff_not_conflict _ 0).2
      ((conflict_atB b 0 _).not.1 (not_conflict_of_fits (organizational_atoms hO) ((hfit i O b).2 h)))

theorem movement_accounts_iff [Finite ι] (hf : ∀ i, (pos i ∪ neg i).Finite) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∃ b : ι → ℕ, ∀ i, Fits O (b i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b, Fits O b (pos i) (neg i)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  constructor
  · rintro ⟨O, hO, -, b, h⟩
    refine ⟨fun i => ⟨O, hO, _, h i⟩, fun i j X c hm hc => ?_⟩
    exact ((organizational_atoms hO).components X ⟨c, _, (h j).1 _ hc⟩ (b i)).1 ((h i).1 _ hm)
  · intro h
    obtain ⟨β, hβ⟩ := Countable.exists_injective_nat ι
    obtain ⟨O, hO, hN, h⟩ := (exists_org_iff hβ hf N).2 h
    exact ⟨O, hO, hN, β, h⟩

theorem recorded_bearers_iff [Finite ι] (b : ι → ℕ) (hf : ∀ i, (pos i ∪ neg i).Finite) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ i, Fits O (b i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b', ∀ j, b j = b i → Fits O b' (pos j) (neg j)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  have key := exists_org_iff (ι := Set.range b) (β := Subtype.val) Subtype.val_injective
    (pos := fun n => ⋃ j : {j // b j = n.1}, pos j) (neg := fun n => ⋃ j : {j // b j = n.1}, neg j) (fun n =>
      (Set.finite_iUnion fun j : {j // b j = n.1} => hf j.1).subset (by rw [← Set.iUnion_union_distrib])) N
  have fit (O : Org) (c n : ℕ) : Fits O c (⋃ j : {j // b j = n}, pos j) (⋃ j : {j // b j = n}, neg j) ↔
      ∀ j, b j = n → Fits O c (pos j) (neg j) := by
    simp only [Fits, Set.mem_iUnion, Subtype.exists, exists_prop, forall_exists_index, and_imp]
    exact ⟨fun h j hj => ⟨fun k hk => h.1 k j hj hk, fun k hk => h.2 k j hj hk⟩,
      fun h => ⟨fun k j hj hk => (h j hj).1 k hk, fun k j hj hk => (h j hj).2 k hk⟩⟩
  simp only [fit, Subtype.forall, Set.mem_range, Set.mem_iUnion, Subtype.exists, exists_prop, forall_exists_index,
    not_exists, not_and, forall_apply_eq_imp_iff, and_imp] at key
  refine Iff.trans ⟨fun ⟨O, h1, h2, h⟩ => ⟨O, h1, h2, fun i j hj => hj ▸ h j⟩,
    fun ⟨O, h1, h2, h⟩ => ⟨O, h1, h2, fun i => h i i rfl⟩⟩ (key.trans (and_congr_right fun _ => ?_))
  exact ⟨fun h i j X c hm => h i j X c i rfl hm j rfl, fun h _ _ X c i _ hm j _ => h i j X c hm⟩

#print axioms exists_org_iff
#print axioms movement_accounts_iff
#print axioms recorded_bearers_iff
#print axioms fits_at_iff

end Calibration.B075.VisitedRecords
