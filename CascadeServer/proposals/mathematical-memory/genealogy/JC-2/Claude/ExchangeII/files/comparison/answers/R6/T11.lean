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
    { adm := shape A 0
      en := fun z c => match z, c with
        | .inl s, .inl _ => s ∈ B
        | .inl s, .inr _ => s ∈ A
        | .inr k, .inr j => k = j + 1
        | .inr _, .inl _ => False
      resp := fun z c => match c with
        | .inl _ => {z}
        | .inr j => {.inr j} }
  have hiter : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext z
      change z ∈ N.adm ∧ (∃ c, N.en z c ∧ N.resp z c ⊆ iter N n) ↔ _
      rw [ih]
      rcases z with s | k
      · refine ⟨fun hz => hz.1, fun hs => ⟨hs, .inr n, hs, ?_⟩⟩
        rintro _ rfl
        exact le_refl n
      · constructor
        · rintro ⟨_, c, hc, hr⟩
          rcases c with u | j
          · exact hc.elim
          · have : n ≤ j := hr rfl
            change k = j + 1 at hc
            change n + 1 ≤ k
            omega
        · intro hk
          change n + 1 ≤ k at hk
          refine ⟨Nat.zero_le _, .inr (k - 1), show k = k - 1 + 1 by omega, ?_⟩
          rintro _ rfl
          change n ≤ k - 1
          omega
  refine ⟨N, hiter, Set.Subset.antisymm ?_ ?_⟩
  · have hfix : V N ⊆ P N (V N) := (P N).map_gfp.ge
    have hinr : ∀ k, Sum.inr k ∉ V N := by
      intro k
      induction k with
      | zero =>
        intro h0
        obtain ⟨_, c, hc, _⟩ := hfix h0
        rcases c with u | j
        · exact hc
        · change 0 = j + 1 at hc; omega
      | succ k ih =>
        intro h0
        obtain ⟨_, c, hc, hr⟩ := hfix h0
        rcases c with u | j
        · exact hc
        · change k + 1 = j + 1 at hc
          obtain rfl : k = j := by omega
          exact ih (hr rfl)
    rintro z hz
    rcases z with s | k
    · obtain ⟨_, c, hc, hr⟩ := hfix hz
      rcases c with u | j
      · exact ⟨s, hc, rfl⟩
      · exact absurd (hr rfl) (hinr j)
    · exact absurd hz (hinr k)
  · apply OrderHom.le_gfp
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨h hs, .inl (), hs, ?_⟩
    rintro _ rfl
    exact ⟨s, hs, rfl⟩

end Task
#print axioms Task.goal
