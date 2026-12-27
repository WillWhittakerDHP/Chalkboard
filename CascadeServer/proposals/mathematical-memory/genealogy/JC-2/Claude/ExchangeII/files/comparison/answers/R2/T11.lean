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
    ⟨shape A 0, fun s c => match s, c with
      | .inl s, .inl _ => s ∈ B
      | .inl _, .inr _ => True
      | .inr k, .inl _ => 1 ≤ k
      | .inr _, .inr _ => False,
     fun s c => match s, c with
      | .inl s, .inl _ => {.inl s}
      | .inl _, .inr m => {.inr m}
      | .inr k, _ => {.inr (k - 1)}⟩
  have hit : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter, ih]
      ext z
      rcases z with s | k
      · constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, .inr n, trivial, by rintro _ rfl; exact le_refl n⟩
      · constructor
        · rintro ⟨-, c | c, hc, hr⟩
          · have h1 : n ≤ k - 1 := hr (show Sum.inr (k - 1) ∈ _ from rfl)
            have h2 : 1 ≤ k := hc
            change n + 1 ≤ k
            omega
          · exact hc.elim
        · intro h
          have h : n + 1 ≤ k := h
          refine ⟨Nat.zero_le k, .inl (), show 1 ≤ k by omega, ?_⟩
          rintro _ rfl
          change n ≤ k - 1
          omega
  refine ⟨N, hit, Set.Subset.antisymm ?_ ?_⟩
  · have hno : ∀ k, Sum.inr k ∉ V N := fun k hk => by
      have := V_sub_iter N (k + 1) hk
      rw [hit] at this
      have : k + 1 ≤ k := this
      omega
    rintro (s | k) hz
    · have hz' : Sum.inl s ∈ P N (V N) := (P N).map_gfp.ge hz
      obtain ⟨-, c | c, hc, hr⟩ := hz'
      · exact ⟨s, hc, rfl⟩
      · exact (hno c (hr rfl)).elim
    · exact (hno k hz).elim
  · refine (P N).le_gfp ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨h hs, .inl (), hs, by rintro _ rfl; exact ⟨s, hs, rfl⟩⟩

end Task

#print axioms Task.goal
