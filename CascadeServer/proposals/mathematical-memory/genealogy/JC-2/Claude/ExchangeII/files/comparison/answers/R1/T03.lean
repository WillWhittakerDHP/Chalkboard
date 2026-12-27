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

theorem aux (σ : Tree ((Set E × Set E) × ι) O Y) : ∀ {T : Set E} {n : ℕ} {Γ : Set (Set E × Set E)},
    σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n →
    settles R (look t) σ Γ → Δ ⊆ Γ → Inseparable (look t) (avail ι Q (T, Δ)) Δ → Δ ∈ mentionSome R := by
  induction σ with
  | done y => exact fun _ hs hΔ _ => ⟨y, fun x hx => hs x (hΔ hx)⟩
  | ask i k ih =>
    intro T n Γ hw hs hΔ hi
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨⟨h1, h2⟩, hw⟩ := hw
      have hc : ∃ o, ∀ x ∈ Δ, look t i x = o := by
        rcases Δ.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
        · exact ⟨t i.2 ∅, fun _ h => h.elim⟩
        · exact ⟨look t i d, fun x hx => hi i ⟨h1, fun x hx => h2 x (hΔ hx)⟩ x hx d hd⟩
      obtain ⟨o, ho⟩ := hc
      exact ih o (hw o) (hs o) (fun x hx => ⟨hΔ hx, ho x hx⟩)
        (fun j hj => hi j ⟨h1.trans hj.1, hj.2⟩)

theorem goal (h : Solvable R t Q T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (look t) (avail ι Q (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  obtain ⟨σ, hw, hs'⟩ := h
  exact aux σ hw hs' hΔ hs

end Task
