import Mathlib
import CascadeMemory.ChoiceSystem.Viability.FormedPresents

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Viability.FormedPresents (Sys)

variable {S X : Type} (T : Sys S X)

def pre (W : Set S) : Set S :=
  {s | ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ W}

def preSome (W : Set S) : Set S := {s | ∃ x s', T.step s x s' ∧ s' ∈ W}

theorem goal (W : Set S) : preSome T W ⊆ pre T W := by sorry

theorem disproof : ¬ (type_of% @goal) := by
  intro h
  have h1 : true ∈ pre (⟨Set.univ, fun _ _ _ => True⟩ : Sys Bool Unit) {true} :=
    h (S := Bool) (X := Unit) ⟨Set.univ, fun _ _ _ => True⟩ {true} ⟨(), true, trivial, rfl⟩
  obtain ⟨_, _, h2⟩ := h1
  exact Bool.false_ne_true (h2 false trivial)

end Task
