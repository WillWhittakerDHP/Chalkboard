import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Basic

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

variable {S : Type}

def shape (A : Set S) (n : ℕ) : Set (S ⊕ ℕ) :=
  {z | match z with
    | .inl s => s ∈ A
    | .inr k => n ≤ k}

theorem mem_shape {A : Set S} {n : ℕ} {z : S ⊕ ℕ} : z ∈ shape A n ↔ (∃ s ∈ A, z = .inl s) ∨ ∃ k, n ≤ k ∧ z = .inr k := by
  cases z <;> simp [shape]

theorem goal (A B : Set S) (h : B ⊆ A) :
    ∃ N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ),
      (∀ n, iter N n = shape A n) ∧ V N = Sum.inl '' B := by
  let N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ) :=
    ⟨shape A 0, fun z c => match z, c with
      | .inl s, .inl _ => s ∈ B
      | .inl _, .inr _ => True
      | .inr k, _ => 1 ≤ k,
     fun z c => match z, c with
      | .inl s, .inl _ => {.inl s}
      | .inl _, .inr k => {.inr k}
      | .inr k, _ => {.inr (k - 1)}⟩
  have hi : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter, ih]
      ext z
      cases z with
      | inl s =>
        constructor
        · rintro ⟨ha, -⟩; exact ha
        · intro ha
          exact ⟨ha, .inr n, trivial, by rintro _ rfl; exact le_refl n⟩
      | inr k =>
        constructor
        · rintro ⟨-, c, hc, hr⟩
          have h1 : 1 ≤ k := by cases c <;> exact hc
          have h2 : (.inr (k - 1) : S ⊕ ℕ) ∈ shape A n := hr (by cases c <;> exact rfl)
          have h2 : n ≤ k - 1 := h2
          show n + 1 ≤ k
          omega
        · intro hk
          have hk : n + 1 ≤ k := hk
          refine ⟨Nat.zero_le k, .inl (), (by omega : 1 ≤ k), ?_⟩
          rintro _ rfl
          show n ≤ k - 1
          omega
  refine ⟨N, hi, Set.Subset.antisymm ?_ ?_⟩
  · have hr : ∀ k : ℕ, (.inr k : S ⊕ ℕ) ∉ V N := fun k hk => by
      have := V_sub_iter N (k + 1) hk
      rw [hi] at this
      exact absurd (show k + 1 ≤ k from this) (by omega)
    intro z hz
    cases z with
    | inr k => exact absurd hz (hr k)
    | inl s =>
      obtain ⟨-, c, hc, h'⟩ := (P N).map_gfp.ge hz
      cases c with
      | inl _ => exact ⟨s, hc, rfl⟩
      | inr k => exact absurd (h' rfl) (hr k)
  · refine (P N).le_gfp ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨h hs, .inl (), hs, by rintro _ rfl; exact ⟨s, hs, rfl⟩⟩

end Task
