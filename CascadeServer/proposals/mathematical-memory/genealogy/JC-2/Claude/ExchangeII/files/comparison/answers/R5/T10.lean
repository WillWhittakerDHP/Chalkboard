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

theorem field_eq (k : ℕ) (K : List Item) (v : Fin 2) :
    Field (fits k K) (fun g => g v) = {b | ∀ b', top k K v = some b' → b = b'} := by
  ext b
  constructor
  · rintro ⟨g, hg, rfl⟩ b' h
    exact hg v b' h
  · intro h
    refine ⟨fun w => if w = v then b else (top k K w).getD false, fun w c hc => ?_, by simp⟩
    by_cases e : w = v
    · subst e; simpa using h c hc
    · simp [e, hc]

theorem goal (k : ℕ) (L M : List Item) (v : Fin 2) (h : ∀ e ∈ M, e.num ≤ k → e.pos ≠ v) :
    Field (fits k (L ++ M)) (fun g => g v) = Field (fits k L) (fun g => g v) := by
  have e : top k (L ++ M) v = top k L v := by
    have : sel k M v = [] := by
      rw [sel, List.filter_eq_nil_iff]
      intro a ha c
      simp at c
      exact h a ha c.1 c.2
    unfold top
    rw [show sel k (L ++ M) v = sel k L v ++ sel k M v from List.filter_append .., this, List.append_nil]
  rw [field_eq, field_eq, e]

end Task
