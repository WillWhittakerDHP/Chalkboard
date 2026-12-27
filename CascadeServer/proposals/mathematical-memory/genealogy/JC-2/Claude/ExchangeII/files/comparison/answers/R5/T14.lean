import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Computable

set_option autoImplicit false

namespace Task

open Cascade.ChoiceSystem.Predecessor

def sysA (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

def sysB (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem goal {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => sysA (Q e)) ∧ ComputablyPresented fun e => sysB (Q e) := by
  have h1 : ComputablePred fun _ : ℕ × ℕ => True :=
    ⟨inferInstance, (Computable.const true).of_eq fun _ => by simp⟩
  have hdq : Computable fun a : (ℕ × ℕ) × ℕ => @decide (Q a.1.1 a.2) (Classical.dec _) := by
    obtain ⟨_, h⟩ := hQ
    have := h.comp (Computable.pair (Computable.fst.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))) Computable.snd)
    exact this.of_eq fun a => by congr
  have heq : ∀ {α : Type} [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
      Computable fun a => decide (f a = g a) := by
    intro α _ f g hf hg
    have : Computable₂ fun x y : ℕ => decide (x = y) :=
      (PrimrecRel.decide (Primrec.eq (α := ℕ))).to_comp
    exact this.comp hf hg
  have hand : Computable₂ (and) := Primrec.and.to_comp
  have hor : Computable₂ (or) := Primrec.or.to_comp
  have hnot : Computable not := Primrec.not.to_comp
  have cs : Computable fun a : (ℕ × ℕ) × ℕ => a.1.2 := Computable.snd.comp Computable.fst
  have cc : Computable fun a : (ℕ × ℕ) × ℕ => a.2 := Computable.snd
  have r1 : Computable fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 := Computable.snd
  have r2 : Computable fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.2 + 1 :=
    Computable.succ.comp (Computable.snd.comp Computable.fst)
  classical
  have hresp : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 = a.1.2 + 1 :=
    ⟨inferInstance, (heq _ _ r1 r2).of_eq fun a => by congr⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact h1
  · refine ⟨fun _ => Classical.dec _, ?_⟩
    refine (hand.comp (heq _ _ cs cc) (hnot.comp hdq)).of_eq fun a => ?_
    rw [Bool.eq_iff_iff]; simp [sysA]; try exact (@decide_eq_true_iff _ (_)).symm
  · exact hresp
  · exact h1
  · refine ⟨fun _ => Classical.dec _, ?_⟩
    refine (hor.comp (heq _ _ cs (Computable.const 0))
      (hand.comp (heq _ _ cs (Computable.succ.comp cc)) hdq)).of_eq fun a => ?_
    rw [Bool.eq_iff_iff]; simp [sysB]; try exact (@decide_eq_true_iff _ (_)).symm
  · exact hresp

end Task
