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

theorem layer_mono (G : Set S) : Monotone (layer T G) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih => exact (fixStep T G).mono ih

theorem goal {I O : Type} [Finite O] (K G : Set (List (I × O))) :
    least (listSys K) G = ⋃ n, layer (listSys K) G n := by
  apply Set.Subset.antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro h (hG | ⟨i, hi, hall⟩)
    · exact Set.mem_iUnion.2 ⟨0, hG⟩
    · have : ∀ o, ∃ n, (i, o) :: h ∈ K → (i, o) :: h ∈ layer (listSys K) G n := fun o => by
        by_cases ho : (i, o) :: h ∈ K
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hall _ ⟨o, rfl, ho⟩)
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h ho⟩
      choose N hN using this
      obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
      refine Set.mem_iUnion.2 ⟨M + 1, .inr ⟨i, hi, ?_⟩⟩
      rintro _ ⟨o, rfl, ho⟩
      exact layer_mono _ G (hM ⟨o, rfl⟩) (hN o ho)
  · refine Set.iUnion_subset fun n => ?_
    have hf : fixStep (listSys K) G (least (listSys K) G) = least (listSys K) G := OrderHom.map_lfp _
    induction n with
    | zero => rw [← hf]; exact Set.subset_union_left
    | succ n ih => rw [← hf]; exact (fixStep (listSys K) G).mono ih

end Task
