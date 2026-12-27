import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Computable

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

def sysA (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

def sysB (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem goal {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => sysA (Q e)) ∧ ComputablyPresented fun e => sysB (Q e) := by
  obtain ⟨dq, hq⟩ := hQ
  have : ∀ a b, Decidable (Q a b) := fun a b => dq (a, b)
  have hq' : Computable fun x : ℕ × ℕ => decide (Q x.1 x.2) := by
    convert hq
  have eqc : ∀ {α : Type} [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
      Computable fun a => decide (f a = g a) := fun f g hf hg =>
    (Primrec.eq (α := ℕ)).decide.to_comp.comp hf hg
  have resp : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 = a.1.2 + 1 :=
    ⟨inferInstance, eqc _ _ Computable.snd (Computable.succ.comp (Computable.snd.comp Computable.fst))⟩
  have tr : ComputablePred fun _ : ℕ × ℕ => True :=
    ⟨inferInstance, by simpa using Computable.const true⟩
  have c1 : Computable fun a : (ℕ × ℕ) × ℕ => a.1.2 := Computable.snd.comp Computable.fst
  have h2 : Computable fun a : (ℕ × ℕ) × ℕ => decide (Q a.1.1 a.2) :=
    hq'.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact tr
  · show ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = a.2 ∧ ¬ Q a.1.1 a.2
    refine ⟨inferInstance, ?_⟩
    have h1 := eqc _ _ c1 (Computable.snd (α := ℕ × ℕ) (β := ℕ))
    exact (Primrec.and.to_comp.comp h1 (Primrec.not.to_comp.comp h2)).of_eq fun a => by
      simp [Bool.decide_and]
  · exact resp
  · exact tr
  · show ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 = 0 ∨ a.1.2 = a.2 + 1 ∧ Q a.1.1 a.2
    refine ⟨inferInstance, ?_⟩
    have h0 := eqc _ _ c1 (Computable.const (α := (ℕ × ℕ) × ℕ) 0)
    have h1 := eqc _ _ c1 (Computable.succ.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)))
    exact (Primrec.or.to_comp.comp h0 (Primrec.and.to_comp.comp h1 h2)).of_eq fun a => by
      simp [Bool.decide_and, Bool.decide_or]
  · exact resp

end Task

#print axioms Task.goal
