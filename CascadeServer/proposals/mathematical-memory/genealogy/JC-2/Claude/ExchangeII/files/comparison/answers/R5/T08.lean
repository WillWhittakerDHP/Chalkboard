import Mathlib
import CascadeMemory.ChoiceSystem.Viability.FormedPresents

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Viability.FormedPresents (Sys)

variable {S X : Type} (T : Sys S X)

def pre (W : Set S) : Set S :=
  {s | ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ W}

def layer (G : Set S) : ℕ → Set S
  | 0 => G
  | n + 1 => G ∪ pre T (layer G n)

def fixStep (G : Set S) : Set S →o Set S :=
  ⟨fun W => G ∪ pre T W, fun _ _ h => Set.union_subset_union_right _ fun _ ⟨x, hx, hall⟩ => ⟨x, hx, fun s' hs' => h (hall s' hs')⟩⟩

def least (G : Set S) : Set S := (fixStep T G).lfp

def listSys {I O : Type} (K : Set (List (I × O))) : Sys (List (I × O)) I :=
  ⟨K, fun h i h' => ∃ o, h' = (i, o) :: h ∧ h' ∈ K⟩

theorem goal {I O : Type} [Finite O] (K G : Set (List (I × O))) :
    least (listSys K) G = ⋃ n, layer (listSys K) G n := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    rintro h (hG | ⟨i, ⟨h', hh'⟩, hall⟩)
    · exact Set.mem_iUnion.2 ⟨0, hG⟩
    · have mono : ∀ n, layer (listSys K) G n ⊆ layer (listSys K) G (n+1) := by
        intro n
        induction n with
        | zero => exact Set.subset_union_left
        | succ n ih => exact (fixStep (listSys K) G).monotone ih
      have mono' : Monotone (layer (listSys K) G) := monotone_nat_of_le_succ mono
      have key : ∀ o : O, (i, o) :: h ∈ K → ∃ n, (i, o) :: h ∈ layer (listSys K) G n := by
        intro o ho
        exact Set.mem_iUnion.1 (hall _ ⟨o, rfl, ho⟩)
      have : ∀ o : O, ∃ n, (i, o) :: h ∈ K → (i, o) :: h ∈ layer (listSys K) G n := by
        intro o
        by_cases ho : (i, o) :: h ∈ K
        · obtain ⟨n, hn⟩ := key o ho
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun c => absurd c ho⟩
      choose n hn using this
      obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
      refine Set.mem_iUnion.2 ⟨N+1, Or.inr ⟨i, ⟨h', hh'⟩, ?_⟩⟩
      rintro s' ⟨o, rfl, ho⟩
      exact mono' (hN ⟨o, rfl⟩) (hn o ho)
  · apply Set.iUnion_subset
    intro n
    have fp : fixStep (listSys K) G (least (listSys K) G) = least (listSys K) G :=
      OrderHom.map_lfp _
    induction n with
    | zero => rw [← fp]; exact Set.subset_union_left
    | succ n ih =>
      rw [← fp]
      exact (fixStep (listSys K) G).monotone ih

end Task
