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
  obtain ⟨σ, hw, hst⟩ := h
  have key : ∀ (σ : Tree ((Set E × Set E) × ι) O Y) (T' : Set E) (Γ' Δ' : Set (Set E × Set E)) (n : ℕ),
      σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T', Γ') n →
      settles R (look t) σ Γ' → T ⊆ T' → Δ' ⊆ Γ' → Δ' = Δ →
      Δ ∈ mentionSome R := by
    intro σ
    induction σ with
    | done y => intro T' Γ' Δ' n _ hd _ h1 e; subst e; exact ⟨y, fun x hx => hd x (h1 hx)⟩
    | ask i k ih =>
      intro T' Γ' Δ' n hw hs' hT h1 e
      subst e
      cases n with
      | zero => exact hw.elim
      | succ n =>
        have hiT : T ⊆ i.1.1 := hT.trans hw.1.1
        have hi : i ∈ avail ι Q (T, Δ') := ⟨hiT, fun x hx => hw.1.2 x (h1 hx)⟩
        have ho : ∃ o, ∀ x ∈ Δ', look t i x = o := by
          rcases Δ'.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
          · exact ⟨t i.2 ∅, fun x hx => by rw [h0] at hx; exact hx.elim⟩
          · exact ⟨look t i x0, fun x hx => hs i hi x hx x0 hx0⟩
        obtain ⟨o, ho⟩ := ho
        exact ih o _ _ Δ' n (hw.2 o) (hs' o) hiT (fun x hx => ⟨h1 hx, ho x hx⟩) rfl
  exact key σ T Γ Δ n hw hst subset_rfl hΔ rfl

end Task

#print axioms Task.goal
