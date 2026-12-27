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
  intro l
  have path : ∀ (σ : Tree ((Set E × Set E) × ι) O Y) (T : Set E) (Γ : Set (Set E × Set E)) (n : ℕ),
      σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n → x ∈ Γ →
      ∀ r' ∈ (σ.path (fun x i => look t i x) x).map Prod.fst, Q (after r' x) := by
    intro σ
    induction σ with
    | done y => intro T Γ n _ _ r' hr'; simp [Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.path] at hr'
    | ask i k ih =>
      intro T Γ n hw hx r' hr'
      cases n with
      | zero => exact hw.elim
      | succ n =>
        simp only [Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.path, List.map_cons, List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · exact hw.1.2 x hx
        · exact ih _ _ _ n (hw.2 _) (show x ∈ cell (look t) Γ i (look t i x) from ⟨hx, rfl⟩) r' hr'
  have hl : ∀ r' ∈ l, Q (after r' x) := path σ T Γ n hw hx
  have main : ∀ (l : List (Set E × Set E)) (r : Set E × Set E),
      (r :: l).IsChain (fun r r' => ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x) → Q (after r x) → (∀ r' ∈ l, Q (after r' x)) →
      ∀ m, Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
    intro l
    induction l with
    | nil => intro r _ h _ m; simpa [Cascade.Withdrawal.Ledgers.EntryLedger.runOps] using h
    | cons r' l ih =>
      intro r hc h hl m
      rw [List.isChain_cons_cons] at hc
      obtain ⟨⟨hp, he⟩, hc⟩ := hc
      have h' : Q (after r' x) := hl r' List.mem_cons_self
      rw [List.zipWith_cons_cons, List.flatten_cons, List.take_append,
        Cascade.Withdrawal.Ledgers.EntryLedger.runOps_append]
      by_cases hm : m ≤ (w r r').length
      · rw [Nat.sub_eq_zero_of_le hm]
        simp only [List.take_zero, Cascade.Withdrawal.Ledgers.EntryLedger.runOps_nil]
        exact holds_of_additions_first hp hQ h (he ▸ h') m
      · rw [List.take_of_length_le (le_of_lt (not_le.1 hm)), he]
        exact ih r' hc h' (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _
  exact main l r ho h hl m

end Task

#print axioms Task.goal
