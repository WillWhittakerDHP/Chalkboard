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

theorem goal (A B : Set S) (h : B ⊆ A) :
    ∃ N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ),
      (∀ n, iter N n = shape A n) ∧ V N = Sum.inl '' B := by
  let N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ) :=
    ⟨shape A 0,
     fun s c => match c with
       | .inl _ => ∃ b ∈ B, s = .inl b
       | .inr n => (∃ a ∈ A, s = .inl a) ∨ s = .inr (n + 1),
     fun s c => match c with
       | .inl _ => {s}
       | .inr n => {.inr n}⟩
  have hit : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext z
      change (z ∈ shape A 0 ∧ ∃ c, N.en z c ∧ N.resp z c ⊆ iter N n) ↔ _
      rw [ih]
      cases z with
      | inl a =>
        constructor
        · intro h; exact h.1
        · intro (ha : a ∈ A)
          refine ⟨ha, .inr n, Or.inl ⟨a, ha, rfl⟩, ?_⟩
          rintro w rfl
          exact le_refl n
      | inr k =>
        constructor
        · rintro ⟨_, c, hc, hr⟩
          cases c with
          | inl u => obtain ⟨b, _, e⟩ := hc; cases e
          | inr m =>
            rcases hc with ⟨a, _, e⟩ | e
            · cases e
            · cases e
              have : n ≤ m := hr rfl
              exact Nat.succ_le_succ this
        · intro (hk : n + 1 ≤ k)
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          refine ⟨Nat.zero_le _, .inr m, Or.inr rfl, ?_⟩
          rintro w rfl
          exact (show n ≤ m by omega)
  have notV : ∀ k, (Sum.inr k : S ⊕ ℕ) ∉ V N := by
    intro k hk
    have := V_sub_iter N (k+1) hk
    rw [hit] at this
    exact Nat.not_succ_le_self k this
  refine ⟨N, hit, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    have hz' : z ∈ P N (V N) := (P N).map_gfp.ge hz
    obtain ⟨_, c, hc, hr⟩ := hz'
    cases c with
    | inl u =>
      obtain ⟨b, hb, rfl⟩ := hc
      exact ⟨b, hb, rfl⟩
    | inr m => exact absurd (hr rfl) (notV m)
  · have : Sum.inl '' B ⊆ P N (Sum.inl '' B) := by
      rintro z ⟨b, hb, rfl⟩
      refine ⟨h hb, .inl (), ⟨b, hb, rfl⟩, ?_⟩
      rintro w rfl
      exact ⟨b, hb, rfl⟩
    exact (P N).le_gfp this

end Task

#print axioms Task.goal
