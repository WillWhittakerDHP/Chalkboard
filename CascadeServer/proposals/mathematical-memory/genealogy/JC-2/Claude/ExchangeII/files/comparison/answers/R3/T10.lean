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

theorem field_sub {k : ℕ} {L L' : List Item} {v : Fin 2} (h : top k L v = top k L' v) :
    Field (fits k L) (fun g => g v) ⊆ Field (fits k L') (fun g => g v) := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨fun u => if u = v then g v else (top k L' u).getD true, fun u b hb => ?_, by simp⟩
  by_cases hu : u = v
  · subst hu
    simpa using hg u b (h.trans hb)
  · simp [hu, hb]

theorem goal (k : ℕ) (L M : List Item) (v : Fin 2) (h : ∀ e ∈ M, e.num ≤ k → e.pos ≠ v) :
    Field (fits k (L ++ M)) (fun g => g v) = Field (fits k L) (fun g => g v) := by
  have : top k (L ++ M) v = top k L v := by
    have : sel k M v = [] := by
      unfold sel
      rw [List.filter_eq_nil_iff]
      intro e he hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h e he hc.1 hc.2
    unfold top
    rw [show sel k (L ++ M) v = sel k L v ++ sel k M v from List.filter_append .., this, List.append_nil]
  exact (field_sub this).antisymm (field_sub this.symm)

end Task
