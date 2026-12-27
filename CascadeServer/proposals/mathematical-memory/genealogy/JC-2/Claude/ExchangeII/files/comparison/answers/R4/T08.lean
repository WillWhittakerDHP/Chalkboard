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
  have mono : ∀ n, layer (listSys K) G n ⊆ layer (listSys K) G (n + 1) := by
    intro n
    induction n with
    | zero => exact Set.subset_union_left
    | succ n ih => exact (fixStep (listSys K) G).monotone ih
  have mono' : Monotone (layer (listSys K) G) := monotone_nat_of_le_succ mono
  apply le_antisymm
  · apply OrderHom.lfp_le
    rintro s (hs | ⟨i, hne, hall⟩)
    · exact Set.mem_iUnion.2 ⟨0, hs⟩
    · have : ∀ o : O, ∃ n, (i, o) :: s ∈ K → (i, o) :: s ∈ layer (listSys K) G n := by
        intro o
        by_cases h : (i, o) :: s ∈ K
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hall _ ⟨o, rfl, h⟩)
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun c => absurd c h⟩
      choose f hf using this
      obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
      refine Set.mem_iUnion.2 ⟨N + 1, Or.inr ⟨i, hne, ?_⟩⟩
      rintro s' ⟨o, rfl, h⟩
      exact mono' (hN ⟨o, rfl⟩) (hf o h)
  · refine Set.iUnion_subset fun n => ?_
    have fp : fixStep (listSys K) G (least (listSys K) G) = least (listSys K) G := OrderHom.map_lfp _
    induction n with
    | zero => rw [← fp]; exact Set.subset_union_left
    | succ n ih => rw [← fp]; exact (fixStep (listSys K) G).monotone ih

end Task

#print axioms Task.goal
