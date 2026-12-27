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
  have e : top k (L ++ M) v = top k L v := by
    have : sel k M v = [] := by
      simp only [sel, List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, not_and]
      exact h
    simp only [top, sel, List.filter_append] at this ⊢
    rw [this, List.append_nil]
  have key : ∀ N : List Item, (fun g : Fin 2 → Bool => g v) '' fits k N = {b | ∀ c, top k N v = some c → b = c} := by
    intro N
    ext b
    constructor
    · rintro ⟨g, hg, rfl⟩; exact fun c hc => hg v c hc
    · intro hb
      refine ⟨Function.update (fun u => (top k N u).getD true) v b, fun u c hc => ?_, by simp⟩
      by_cases hu : u = v
      · subst hu; simpa using hb c hc
      · simp [hu, hc]
  change _ '' _ = _ '' _
  rw [key, key, e]

end Task

#print axioms Task.goal
