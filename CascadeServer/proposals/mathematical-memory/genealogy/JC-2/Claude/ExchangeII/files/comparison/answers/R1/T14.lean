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
  have hE := (Primrec.eq (α := ℕ)).decide.to_comp
  have h2 : Computable fun a : (ℕ × ℕ) × ℕ => a.1.2 := Computable.snd.comp Computable.fst
  have hq : Computable fun a : (ℕ × ℕ) × ℕ => decide (Q a.1.1 a.2) :=
    hQ.decide.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hr : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 ∈ ({a.1.2 + 1} : Set ℕ) := by
    refine Computable.computablePred ?_
    exact hE.comp Computable.snd (Computable.succ.comp (Computable.snd.comp Computable.fst))
  have hu : ComputablePred fun a : ℕ × ℕ => a.2 ∈ (Set.univ : Set ℕ) :=
    Computable.computablePred (by simpa using Computable.const true)
  refine ⟨⟨hu, ?_, hr⟩, ⟨hu, ?_, hr⟩⟩
  · refine Computable.computablePred ?_
    have := Primrec.and.to_comp.comp (hE.comp h2 Computable.snd) (Primrec.not.to_comp.comp hq)
    refine this.of_eq fun a => ?_
    rw [Bool.eq_iff_iff]; simp only [sysA, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
  · refine Computable.computablePred ?_
    have := Primrec.or.to_comp.comp (hE.comp h2 (Computable.const 0))
      (Primrec.and.to_comp.comp (hE.comp h2 (Computable.succ.comp Computable.snd)) hq)
    refine this.of_eq fun a => ?_
    rw [Bool.eq_iff_iff]; simp only [sysB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, Nat.succ_eq_add_one]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

end Task
