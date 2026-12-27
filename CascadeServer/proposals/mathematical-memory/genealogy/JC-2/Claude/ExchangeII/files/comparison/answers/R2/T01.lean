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

theorem aux (hQ : Monotone Q) {w : Set E × Set E → Set E × Set E → List (Bool × E)}
    (σ : Tree ((Set E × Set E) × ι) O Y) : ∀ {r : Set E × Set E} {T : Set E} {Γ : Set (Set E × Set E)} {n : ℕ},
    ((r :: (σ.path (fun x i => look t i x) x).map Prod.fst).IsChain fun r r' =>
      ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x) →
    (σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n) →
    x ∈ Γ → Q (after r x) → ∀ (m : ℕ),
    let l := (σ.path (fun x i => look t i x) x).map Prod.fst
    Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
  induction σ with
  | done y => intro r T Γ n _ _ _ h m; simpa [Tree.path, runOps] using h
  | ask i k ih =>
    intro r T Γ n ho hw hx h m
    cases n with
    | zero => exact hw.elim
    | succ n =>
      simp only [Tree.path, List.map_cons, List.isChain_cons_cons] at ho
      obtain ⟨⟨h1, h2⟩, h3⟩ := ho
      have hi : Q (after i.1 x) := hw.1.2 x hx
      simp only [Tree.path, List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.take_append,
        Cascade.Withdrawal.Ledgers.EntryLedger.runOps_append]
      rcases le_total m (w r i.1).length with hm | hm
      · rw [Nat.sub_eq_zero_of_le hm, List.take_zero]
        exact holds_of_additions_first h1 hQ h (h2 ▸ hi) m
      · rw [List.take_of_length_le hm, h2]
        exact ih _ h3 (hw.2 _) ⟨hx, rfl⟩ hi _

theorem goal (hQ : Monotone Q) {w : Set E × Set E → Set E × Set E → List (Bool × E)}
    {σ : Tree ((Set E × Set E) × ι) O Y}
    (ho : (r :: (σ.path (fun x i => look t i x) x).map Prod.fst).IsChain fun r r' =>
      ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x)
    (hw : σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n)
    (hx : x ∈ Γ) (h : Q (after r x)) (m : ℕ) :
    let l := (σ.path (fun x i => look t i x) x).map Prod.fst
    Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
  exact aux hQ (n := n) σ ho hw hx h m

end Task

#print axioms Task.goal
