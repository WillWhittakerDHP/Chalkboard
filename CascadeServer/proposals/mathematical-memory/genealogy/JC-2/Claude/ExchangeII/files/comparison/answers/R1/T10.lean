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
  have ht : top k (L ++ M) v = top k L v := by
    have hM : M.filter (fun e => decide (e.num ≤ k) && decide (e.pos = v)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := h e he
      simpa using this
    unfold top sel
    rw [List.filter_append, hM, List.append_nil]
  have key : ∀ N : List Item, Field (fits k N) (fun g => g v) = {b | ∀ c, top k N v = some c → b = c} := by
    intro N
    ext b
    constructor
    · rintro ⟨g, hg, rfl⟩ c hc
      exact hg v c hc
    · intro hb
      refine ⟨fun u => if u = v then b else (top k N u).getD true, ?_, by simp⟩
      intro u c hc
      by_cases hu : u = v
      · subst hu; simpa using hb c hc
      · simp [hu, hc]
  rw [key, key, ht]

end Task
