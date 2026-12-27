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

theorem goal (hx : ∃ y, R x y) (hx' : ∃ y, R x' y) :
    Solvable R t Q T (n + 1) {x, x'} ↔
      ∃ r i, T ⊆ r.1 ∧ Q (after r x) ∧ Q (after r x') ∧ t i (after r x) ≠ t i (after r x') := by sorry

theorem disproof : ¬ (type_of% @goal) := by
  intro h
  let x : Set Unit × Set Unit := (∅, ∅)
  have := @h Unit Empty Unit Unit (fun i => i.elim) (fun _ => True) (fun _ _ => True) 0 ∅ x x ⟨(), trivial⟩ ⟨(), trivial⟩
  have hs : Solvable (E := Unit) (ι := Empty) (O := Unit) (Y := Unit) (fun _ _ => True) (fun i => i.elim) (fun _ => True) ∅ (0+1) {x, x} :=
    ⟨.done (), trivial, fun _ _ => trivial⟩
  obtain ⟨_, i, _⟩ := this.1 hs
  exact i.elim

#print axioms Task.disproof

end Task
