import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Computable

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

def sysA (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

def sysB (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem goal {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => sysA (Q e)) ∧ ComputablyPresented fun e => sysB (Q e) := by
  classical
  have hs : Computable fun a : (ℕ × ℕ) × ℕ => a.1.2 := Computable.snd.comp .fst
  have hq : Computable fun a : (ℕ × ℕ) × ℕ => decide (Q a.1.1 a.2) :=
    hQ.decide.comp ((Computable.fst.comp .fst).pair .snd)
  have heq := (Primrec.eq (α := ℕ)).decide.to_comp
  have hand := Primrec.and.to_comp
  have hor := Primrec.or.to_comp
  have hu : ComputablePred fun _ : ℕ × ℕ => True := Computable.computablePred (by simpa using Computable.const true)
  have hr : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 = a.1.2 + 1 :=
    Computable.computablePred (heq.comp Computable.snd (Computable.succ.comp (Computable.snd.comp .fst)))
  refine ⟨⟨hu, ?_, hr⟩, ⟨hu, ?_, hr⟩⟩
  · change ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = a.2 ∧ ¬ Q a.1.1 a.2
    refine Computable.computablePred ?_
    simp only [Bool.decide_and, decide_not]
    exact hand.comp (heq.comp hs .snd) (Primrec.not.to_comp.comp hq)
  · change ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = 0 ∨ a.1.2 = a.2 + 1 ∧ Q a.1.1 a.2
    refine Computable.computablePred ?_
    simp only [Bool.decide_and, Bool.decide_or]
    exact hor.comp (heq.comp hs (.const 0)) (hand.comp (heq.comp hs (Computable.succ.comp .snd)) hq)

end Task

#print axioms Task.goal
