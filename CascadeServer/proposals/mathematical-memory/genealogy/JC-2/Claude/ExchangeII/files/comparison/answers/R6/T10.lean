import Mathlib
import Cascade.Answer.Field

set_option autoImplicit false

namespace Task

open Cascade.Answer

structure Item where
  pos : Fin 2
  val : Bool
  num : ℕ
  deriving DecidableEq

def sel (k : ℕ) (L : List Item) (v : Fin 2) : List Item :=
  L.filter fun e => decide (e.num ≤ k) && decide (e.pos = v)

def top (k : ℕ) (L : List Item) (v : Fin 2) : Option Bool := ((sel k L v).getLast?).map Item.val

def fits (k : ℕ) (L : List Item) : Set (Fin 2 → Bool) := {h | ∀ v b, top k L v = some b → h v = b}

theorem goal (k : ℕ) (L M : List Item) (v : Fin 2) (h : ∀ e ∈ M, e.num ≤ k → e.pos ≠ v) :
    Field (fits k (L ++ M)) (fun g => g v) = Field (fits k L) (fun g => g v) := by
  have hs : sel k (L ++ M) v = sel k L v := by
    unfold sel
    rw [List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
    intro e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact h e he
  have ht : top k (L ++ M) v = top k L v := by unfold top; rw [hs]
  have key : ∀ (L1 L2 : List Item), top k L1 v = top k L2 v →
      Field (fits k L1) (fun g => g v) ⊆ Field (fits k L2) (fun g => g v) := by
    rintro L1 L2 e a ⟨g, hg, rfl⟩
    refine ⟨fun u => if u = v then g v else (top k L2 u).getD false, fun u b hu => ?_, by simp⟩
    by_cases huv : u = v
    · subst huv
      simp only [if_true]
      exact hg u b (e.trans hu)
    · simp [huv, hu]
  exact Set.Subset.antisymm (key _ _ ht) (key _ _ ht.symm)

end Task
#print axioms Task.goal
