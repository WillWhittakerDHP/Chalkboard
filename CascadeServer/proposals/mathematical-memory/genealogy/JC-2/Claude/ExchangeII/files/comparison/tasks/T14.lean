import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Computable

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

def sysA (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

def sysB (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem goal {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => sysA (Q e)) ∧ ComputablyPresented fun e => sysB (Q e) := by sorry

end Task
