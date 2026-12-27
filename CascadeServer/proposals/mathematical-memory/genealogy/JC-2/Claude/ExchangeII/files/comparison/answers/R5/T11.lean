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
  classical
  let N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ) :=
    ⟨shape A 0, fun s c => match s, c with
      | .inl a, .inl _ => a ∈ B
      | .inl _, .inr _ => True
      | .inr k, .inr j => k = j + 1
      | .inr _, .inl _ => False,
     fun s c => match c with
      | .inl _ => {s}
      | .inr n => {.inr n}⟩
  have hit : ∀ n, iter N n = shape A n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext z
      show (z ∈ N.adm ∧ ∃ c, N.en z c ∧ N.resp z c ⊆ iter N n) ↔ _
      rw [ih]
      rcases z with a | k
      · constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, .inr n, trivial, ?_⟩
          intro w hw
          rw [show w = .inr n from hw]
          exact le_refl n
      · constructor
        · rintro ⟨-, c, hc, hr⟩
          rcases c with u | j
          · exact hc.elim
          · have h1 : n ≤ j := hr (show Sum.inr j ∈ ({Sum.inr j} : Set (S ⊕ ℕ)) from rfl)
            have h2 : k = j + 1 := hc
            show n + 1 ≤ k
            omega
        · intro h
          have h' : n + 1 ≤ k := h
          refine ⟨Nat.zero_le _, .inr (k-1), show k = k - 1 + 1 by omega, ?_⟩
          intro w hw
          rw [show w = .inr (k-1) from hw]
          show n ≤ k - 1
          omega
  refine ⟨N, hit, ?_⟩
  apply Set.Subset.antisymm
  · have key : ∀ k, (Sum.inr k : S ⊕ ℕ) ∉ V N := by
      intro k hk
      have := V_sub_iter N (k+1) hk
      rw [hit] at this
      have : k + 1 ≤ k := this
      omega
    intro z hz
    have hP : z ∈ P N (V N) := (P N).map_gfp.ge hz
    rcases z with a | k
    · obtain ⟨-, c, hc, hr⟩ := hP
      rcases c with u | j
      · exact ⟨a, hc, rfl⟩
      · exact absurd (hr (show Sum.inr j ∈ ({Sum.inr j} : Set (S ⊕ ℕ)) from rfl)) (key j)
    · exact absurd hz (key k)
  · apply OrderHom.le_gfp
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨h hb, .inl (), hb, ?_⟩
    intro w hw
    rw [show w = .inl b from hw]
    exact ⟨b, hb, rfl⟩

end Task
