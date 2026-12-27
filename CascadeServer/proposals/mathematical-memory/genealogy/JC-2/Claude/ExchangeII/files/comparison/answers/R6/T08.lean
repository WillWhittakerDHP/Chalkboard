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
  have mono : Monotone (layer (listSys K) G) := by
    have pm : ∀ {A B : Set (List (I × O))}, A ⊆ B → pre (listSys K) A ⊆ pre (listSys K) B :=
      fun h _ ⟨x, hx, hall⟩ => ⟨x, hx, fun s' hs' => h (hall s' hs')⟩
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact Set.subset_union_left
    | succ n ih => exact Set.union_subset_union_right _ (pm ih)
  apply le_antisymm
  · apply OrderHom.lfp_le
    refine Set.union_subset (Set.subset_iUnion (layer (listSys K) G) 0) ?_
    rintro h ⟨x, hx, hall⟩
    have : ∀ o : O, ∃ n, (listSys K).step h x ((x, o) :: h) → (x, o) :: h ∈ layer (listSys K) G n := by
      intro o
      by_cases hs : (listSys K).step h x ((x, o) :: h)
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hall _ hs)
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun c => absurd c hs⟩
    choose f hf using this
    obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
    refine Set.mem_iUnion.2 ⟨N + 1, Or.inr ⟨x, hx, fun s' hs' => ?_⟩⟩
    obtain ⟨o, rfl, hK⟩ := hs'
    exact mono (hN ⟨o, rfl⟩) (hf o ⟨o, rfl, hK⟩)
  · refine Set.iUnion_subset fun n => ?_
    have fix : fixStep (listSys K) G (least (listSys K) G) = least (listSys K) G := OrderHom.map_lfp _
    induction n with
    | zero => rw [← fix]; exact Set.subset_union_left
    | succ n ih =>
      rw [← fix]
      exact Set.union_subset_union_right _ fun _ ⟨x, hx, hall⟩ => ⟨x, hx, fun s' hs' => ih (hall s' hs')⟩

end Task
#print axioms Task.goal
