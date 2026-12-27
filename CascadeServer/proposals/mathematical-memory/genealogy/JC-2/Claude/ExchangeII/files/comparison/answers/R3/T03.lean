import CascadeMemory.Settling.Remedies.ChangingAccess
import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Dynamics.FutureEquivalence.IgnoredEdits

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Settling Cascade.Settling.Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Dynamics.FutureEquivalence.IgnoredEdits
open Cascade.Withdrawal.Ledgers.EntryLedger (runOps)

variable {E ι O Y : Type} {t : ι → Set E → O} {Q : Set E → Prop} {R : Set E × Set E → Y → Prop} {n : ℕ}
  {Γ Δ : Set (Set E × Set E)} {T A : Set E} {r x x' : Set E × Set E}

def look (t : ι → Set E → O) (i : (Set E × Set E) × ι) (x : Set E × Set E) : O := t i.2 (after i.1 x)

def avail (ι : Type) (Q : Set E → Prop) (q : Set E × Set (Set E × Set E)) : Set ((Set E × Set E) × ι) :=
  {i | q.1 ⊆ i.1.1 ∧ ∀ x ∈ q.2, Q (after i.1 x)}

def Solvable (R : Set E × Set E → Y → Prop) (t : ι → Set E → O) (Q : Set E → Prop) (T : Set E) (n : ℕ)
    (Γ : Set (Set E × Set E)) : Prop :=
  SettleableFrom R (look t) (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n Γ

theorem goal (h : Solvable R t Q T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (look t) (avail ι Q (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  obtain ⟨σ, hw, hσ⟩ := h
  induction σ generalizing T Γ n with
  | done y => exact ⟨y, fun x hx => hσ x (hΔ hx)⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hi : i ∈ avail ι Q (T, Δ) := ⟨hw.1.1, fun x hx => hw.1.2 x (hΔ hx)⟩
      have ho : ∃ o, ∀ x ∈ Δ, look t i x = o := by
        rcases Δ.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
        · exact ⟨t i.2 ∅, by simp⟩
        · exact ⟨look t i d, fun x hx => hs i hi x hx d hd⟩
      obtain ⟨o, ho⟩ := ho
      exact ih o (T := i.1.1) (Γ := cell (look t) Γ i o) (fun x hx => ⟨hΔ hx, ho x hx⟩)
        (fun j hj => hs j ⟨hi.1.trans hj.1, hj.2⟩) (hw.2 o) (hσ o)

end Task
