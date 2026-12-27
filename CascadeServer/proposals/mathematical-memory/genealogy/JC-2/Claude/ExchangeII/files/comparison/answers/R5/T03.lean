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

theorem ins_ok {E ι O Y : Type} {t : ι → Set E → O} {Q : Set E → Prop} {R : Set E × Set E → Y → Prop}
    (Δ : Set (Set E × Set E)) (d : Set E × Set E) (hd : d ∈ Δ) :
    ∀ (σ : Tree ((Set E × Set E) × ι) O Y) (n : ℕ) (T : Set E) (Γ : Set (Set E × Set E)), Δ ⊆ Γ →
      σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n →
      settles R (look t) σ Γ → Inseparable (look t) (avail ι Q (T, Δ)) Δ → Δ ∈ mentionSome R
  | .done y, _, _, _, hs, _, h, _ => ⟨y, fun x hx => h x (hs hx)⟩
  | .ask _ _, 0, _, _, _, hw, _, _ => hw.elim
  | .ask i k, n+1, T, Γ, hs, hw, h, hi => by
    have hav : i ∈ avail ι Q (T, Δ) := ⟨hw.1.1, fun x hx => hw.1.2 x (hs hx)⟩
    refine ins_ok Δ d hd (k (look t i d)) n i.1.1 (cell (look t) Γ i (look t i d)) ?_ (hw.2 _) (h _) ?_
    · intro x hx
      exact ⟨hs hx, hi i hav x hx d hd⟩
    · intro j hj
      exact hi j ⟨Set.Subset.trans hw.1.1 hj.1, hj.2⟩

theorem some_y {E ι O Y : Type} {t : ι → Set E → O} {Q : Set E → Prop} {R : Set E × Set E → Y → Prop} :
    ∀ (σ : Tree ((Set E × Set E) × ι) O Y), Nonempty Y ∨ (IsEmpty O)
  | .done y => .inl ⟨y⟩
  | .ask i k => by
    by_cases h : IsEmpty O
    · exact .inr h
    · rw [not_isEmpty_iff] at h
      obtain ⟨o⟩ := h
      exact some_y (t := t) (Q := Q) (R := R) (k o)

theorem goal (h : Solvable R t Q T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (look t) (avail ι Q (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  have hsep := hs
  clear hs
  obtain ⟨σ, hw, hs⟩ := h
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · rcases some_y (t := t) (Q := Q) (R := R) σ with ⟨⟨y⟩⟩ | h
    · exact ⟨y, fun x hx => hx.elim⟩
    · cases σ with
      | done y => exact ⟨y, fun x hx => hx.elim⟩
      | ask i k => exact (h.false (t i.2 ∅)).elim
  · exact ins_ok Δ d hd σ n T Γ hΔ hw hs hsep

end Task
