import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Computable

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

def sysA (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

def sysB (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem goal {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => sysA (Q e)) ∧ ComputablyPresented fun e => sysB (Q e) := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.1 hQ
  have hQ' : ∀ e c, Q e c ↔ f (e, c) = true := fun e c => by
    have := congrFun he (e, c); simp only at this; rw [this]
  have eqc : Computable₂ fun a b : ℕ => decide (a = b) := (Primrec.eq (α := ℕ)).decide.to_comp
  have hresp : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 = a.1.2 + 1 := by
    refine Computable.computablePred ?_
    exact eqc.comp Computable.snd (Computable.succ.comp (Computable.snd.comp Computable.fst))
  have hadm : ComputablePred fun _ : ℕ × ℕ => True :=
    Computable.computablePred ((Computable.const true).of_eq fun _ => by simp)
  have hfc : Computable fun a : (ℕ × ℕ) × ℕ => f (a.1.1, a.2) :=
    hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hadm.of_eq fun _ => by simp [sysA]
  · have h : ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = a.2 ∧ ¬ Q a.1.1 a.2 := by
      refine ComputablePred.computable_iff.2 ⟨fun a => and (decide (a.1.2 = a.2)) (not (f (a.1.1, a.2))),
        Primrec.and.to_comp.comp (eqc.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (Primrec.not.to_comp.comp hfc), funext fun a => ?_⟩
      simp [hQ']
    exact h
  · exact hresp.of_eq fun _ => by simp [sysA]
  · exact hadm.of_eq fun _ => by simp [sysB]
  · have h : ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = 0 ∨ a.1.2 = a.2 + 1 ∧ Q a.1.1 a.2 := by
      have h1 : Computable fun a : (ℕ × ℕ) × ℕ => decide (a.1.2 = 0) :=
        eqc.comp (Computable.snd.comp Computable.fst) (Computable.const 0)
      have h2 : Computable fun a : (ℕ × ℕ) × ℕ => decide (a.1.2 = a.2 + 1) :=
        eqc.comp (Computable.snd.comp Computable.fst) (Computable.succ.comp Computable.snd)
      refine ComputablePred.computable_iff.2 ⟨fun a => or (decide (a.1.2 = 0))
        (and (decide (a.1.2 = a.2 + 1)) (f (a.1.1, a.2))),
        Primrec.or.to_comp.comp h1 (Primrec.and.to_comp.comp h2 hfc), funext fun a => ?_⟩
      simp [hQ']
    exact h
  · exact hresp.of_eq fun _ => by simp [sysB]

end Task
#print axioms Task.goal
