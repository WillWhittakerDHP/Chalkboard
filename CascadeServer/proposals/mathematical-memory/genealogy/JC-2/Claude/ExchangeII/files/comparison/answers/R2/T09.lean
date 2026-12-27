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
  obtain ⟨_, _, _, _, _, hne⟩ := (h (E := Unit) (ι := Unit) (O := Unit) (Y := Unit) (t := fun _ _ => ())
    (Q := fun _ => True) (R := fun _ _ => True) (n := 0) (T := ∅) (x := (∅, ∅)) (x' := (∅, ∅))
    ⟨(), trivial⟩ ⟨(), trivial⟩).1 ⟨.done (), trivial, fun _ _ => trivial⟩
  exact hne rfl

end Task

#print axioms Task.disproof
