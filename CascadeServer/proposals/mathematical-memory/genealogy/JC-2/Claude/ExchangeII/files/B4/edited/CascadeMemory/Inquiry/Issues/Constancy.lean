import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic

/-! # One value on each cell, pairs, and smallest failures -/

set_option autoImplicit false
namespace Cascade.Inquiry.Issues.Constancy

section Constancy
variable {X A O : Type*} {f : X → A} {S Γ : Set X}

theorem const_iff_of_nonempty (hS : S.Nonempty) :
    (∃ a, ∀ x ∈ S, f x = a) ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y :=
  ⟨fun ⟨_, h⟩ x hx y hy => (h x hx).trans (h y hy).symm, fun h => ⟨f hS.some, fun x hx => h x hx _ hS.some_mem⟩⟩

theorem const_iff [Nonempty A] : (∃ a, ∀ x ∈ S, f x = a) ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  · exact const_iff_of_nonempty hS

/-- One value on each cell of a relational reading is one value on each pair with a possible reading in common. -/
theorem cells_const_iff [Nonempty A] {P : X → O → Prop} : (∀ o, ∃ a, ∀ x, x ∈ Γ ∧ P x o → f x = a) ↔
    ∀ o, ∀ x ∈ Γ, ∀ y ∈ Γ, P x o → P y o → f x = f y :=
  forall_congr' fun o => (const_iff (S := {x | x ∈ Γ ∧ P x o})).trans
    ⟨fun h x hx y hy hp hq => h x ⟨hx, hp⟩ y ⟨hy, hq⟩, fun h x hx y hy => h x hx.1 y hy.1 hx.2 hy.2⟩

/-- For a family closed under subsets, in which every failure below `Γ` contains a smallest one. -/
theorem mem_iff_forall_minimal {I : Set (Set X)} (hI : IsLowerSet I) {T : Set X}
    (h : T ∉ I → ∃ S ⊆ T, S ∉ I ∧ ∀ S', S' ⊂ S → S' ∈ I) :
    T ∈ I ↔ ∀ S ⊆ T, ¬ (S ∉ I ∧ ∀ S', S' ⊂ S → S' ∈ I) :=
  ⟨fun hT _ hS h => h.1 (hI hS hT), fun hT => by_contra fun hn => let ⟨S, hS, hm⟩ := h hn; hT S hS hm⟩

theorem minimal_nonconst_iff [Nonempty A] :
    ((¬ ∃ a, ∀ x ∈ S, f x = a) ∧ ∀ T, T ⊂ S → ∃ a, ∀ x ∈ T, f x = a) ↔ ∃ x y, f x ≠ f y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hn, hmin⟩
    rw [const_iff] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    refine ⟨x, y, hxy, by_contra fun hne => hxy ?_⟩
    have := hmin {x, y} (LE.le.ssubset_of_ne (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) (Ne.symm hne))
    exact const_iff.1 this x (by simp) y (by simp)
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨fun ⟨a, h⟩ => hxy ((h x (by simp)).trans (h y (by simp)).symm), fun T hT => const_iff.2 ?_⟩
    intro a ha b hb
    by_contra hab
    refine hT.2 ?_
    obtain rfl | rfl := hT.1 ha <;> obtain rfl | rfl := hT.1 hb
    exacts [(hab rfl).elim, Set.insert_subset ha (Set.singleton_subset_iff.2 hb),
      Set.insert_subset hb (Set.singleton_subset_iff.2 ha), (hab rfl).elim]
end Constancy

end Cascade.Inquiry.Issues.Constancy
