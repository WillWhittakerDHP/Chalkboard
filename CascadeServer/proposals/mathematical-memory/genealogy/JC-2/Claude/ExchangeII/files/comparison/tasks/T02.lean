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

end Task
