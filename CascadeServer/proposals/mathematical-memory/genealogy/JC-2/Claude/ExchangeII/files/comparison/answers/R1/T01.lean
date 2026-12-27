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

theorem goal (hQ : Monotone Q) {w : Set E × Set E → Set E × Set E → List (Bool × E)}
    {σ : Tree ((Set E × Set E) × ι) O Y}
    (ho : (r :: (σ.path (fun x i => look t i x) x).map Prod.fst).IsChain fun r r' =>
      ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x)
    (hw : σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n)
    (hx : x ∈ Γ) (h : Q (after r x)) (m : ℕ) :
    let l := (σ.path (fun x i => look t i x) x).map Prod.fst
    Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
  have hrun : ∀ (S : Set E) (u v : List (Bool × E)),
      runOps (editOutside x.2) S (u ++ v) = runOps (editOutside x.2) (runOps (editOutside x.2) S u) v :=
    fun S u v => Cascade.Withdrawal.Ledgers.EntryLedger.runOps_append ..
  induction σ generalizing r T Γ n m with
  | done y => simpa [Tree.path, Cascade.Withdrawal.Ledgers.EntryLedger.runOps_nil] using h
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨⟨h1, h2⟩, hw⟩ := hw
      simp only [Tree.path, List.map_cons, List.isChain_cons_cons] at ho
      obtain ⟨⟨hp, he⟩, ho⟩ := ho
      have hq := h2 x hx
      have := ih (look t i x) ho (hw (look t i x)) (⟨hx, rfl⟩ : x ∈ cell (look t) Γ i _) hq
      simp only [Tree.path, List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.take_append] at this ⊢
      rw [hrun]
      by_cases hm : m ≤ (w r i.1).length
      · rw [Nat.sub_eq_zero_of_le hm]
        simp only [List.take_zero, Cascade.Withdrawal.Ledgers.EntryLedger.runOps_nil]
        exact holds_of_additions_first hp hQ h (he ▸ hq) m
      · rw [List.take_of_length_le (by omega), he]
        exact this _

end Task
