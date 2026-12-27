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
    ⟨shape A 0, fun z c => match z, c with
      | .inl s, .inl _ => s ∈ B
      | .inl _, .inr _ => True
      | .inr k, .inl _ => 1 ≤ k
      | .inr _, .inr _ => False,
     fun z c => match z, c with
      | .inl s, .inl _ => {.inl s}
      | _, .inr n => {.inr n}
      | .inr k, .inl _ => {.inr (k - 1)}⟩
  have hit : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show P N (iter N n) = _
      rw [ih]
      ext z
      rcases z with s | k
      · constructor
        · rintro ⟨hs, -⟩; exact hs
        · intro hs
          refine ⟨hs, .inr n, trivial, ?_⟩
          rintro _ rfl
          exact le_refl n
      · constructor
        · rintro ⟨-, c | c, hc, hr⟩
          · have h1 : n ≤ k - 1 := hr (show Sum.inr (k - 1) ∈ ({.inr (k - 1)} : Set (S ⊕ ℕ)) from rfl)
            have h2 : 1 ≤ k := hc
            show n + 1 ≤ k
            omega
          · exact hc.elim
        · intro (hk : n + 1 ≤ k)
          refine ⟨Nat.zero_le k, .inl (), (show 1 ≤ k by omega), ?_⟩
          rintro _ rfl
          show n ≤ k - 1
          omega
  refine ⟨N, hit, ?_⟩
  have hnat : ∀ k, Sum.inr k ∉ V N := fun k hk => by
    have := V_sub_iter N (k + 1) hk
    rw [hit] at this
    exact absurd (show k + 1 ≤ k from this) (by omega)
  apply Set.Subset.antisymm
  · rintro (s | k) hz
    · obtain ⟨-, c | c, hc, hr⟩ := (P N).map_gfp.ge hz
      · exact ⟨s, hc, rfl⟩
      · exact absurd (hr (show Sum.inr c ∈ ({.inr c} : Set (S ⊕ ℕ)) from rfl)) (hnat c)
    · exact absurd hz (hnat k)
  · refine (P N).le_gfp ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨h hs, .inl (), hs, ?_⟩
    rintro _ rfl
    exact ⟨s, hs, rfl⟩

end Task
