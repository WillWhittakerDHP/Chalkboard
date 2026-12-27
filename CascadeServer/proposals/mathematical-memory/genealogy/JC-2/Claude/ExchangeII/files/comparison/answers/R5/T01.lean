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

theorem prefix_ok {E : Type} {Q : Set E → Prop} (hQ : Monotone Q) (J : Set E) (w : List (Bool × E))
    (S : Set E) (hw : w.Pairwise fun o o' => o'.1 = true → o.1 = true) (h0 : Q S)
    (h1 : Q (runOps (editOutside J) S w)) (m : ℕ) : Q (runOps (editOutside J) S (w.take m)) := by
  have up : ∀ (v : List (Bool × E)) (A : Set E), (∀ o ∈ v, o.1 = true) → A ⊆ runOps (editOutside J) A v := by
    intro v
    induction v with
    | nil => intro A _; exact subset_rfl
    | cons o v ih =>
      intro A h
      refine Set.Subset.trans ?_ (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho)))
      intro i hi
      obtain ⟨b, j⟩ := o
      have hb : b = true := h (b, j) List.mem_cons_self
      rw [mem_editOutside]
      by_cases hJ : i ∈ J
      · exact .inl ⟨hJ, hi⟩
      · by_cases e : i = j
        · exact .inr ⟨hJ, .inl ⟨e, hb⟩⟩
        · exact .inr ⟨hJ, .inr ⟨e, hi⟩⟩
  have down : ∀ (v : List (Bool × E)) (A : Set E), (∀ o ∈ v, o.1 = false) → runOps (editOutside J) A v ⊆ A := by
    intro v
    induction v with
    | nil => intro A _; exact subset_rfl
    | cons o v ih =>
      intro A h
      refine Set.Subset.trans (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))) ?_
      intro i hi
      obtain ⟨b, j⟩ := o
      have hb : b = false := h (b, j) List.mem_cons_self
      rw [mem_editOutside] at hi
      rcases hi with ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · rw [hb] at h; cases h
      · exact h
  by_cases h : ∀ o ∈ w.take m, o.1 = true
  · exact hQ (up _ _ h) h0
  · have hd : ∀ o ∈ w.drop m, o.1 = false := by
      intro o' ho'
      push Not at h
      obtain ⟨o, ho, hf⟩ := h
      rw [← List.take_append_drop m w, List.pairwise_append] at hw
      cases e : o'.1
      · rfl
      · exact absurd (hw.2.2 o ho o' ho' e) hf
    have e : runOps (editOutside J) S w
        = runOps (editOutside J) (runOps (editOutside J) S (w.take m)) (w.drop m) := by
      rw [← Cascade.Withdrawal.Ledgers.EntryLedger.runOps_append, List.take_append_drop]
    rw [e] at h1
    exact hQ (down _ _ hd) h1

theorem chain_ok {E : Type} {Q : Set E → Prop} (hQ : Monotone Q) (x : Set E × Set E)
    (w : Set E × Set E → Set E × Set E → List (Bool × E)) :
    ∀ (l : List (Set E × Set E)) (r : Set E × Set E), (r :: l).IsChain (fun r r' =>
      ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x) →
      Q (after r x) → (∀ r' ∈ l, Q (after r' x)) → ∀ m,
      Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
  intro l
  induction l with
  | nil => intro r _ h _ m; simpa [Cascade.Withdrawal.Ledgers.EntryLedger.runOps_nil] using h
  | cons a l ih =>
    intro r hc h hl m
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨hp, he⟩, hc⟩ := hc
    have ha := hl a List.mem_cons_self
    rw [List.zipWith_cons_cons, List.flatten_cons, List.take_append, Cascade.Withdrawal.Ledgers.EntryLedger.runOps_append]
    by_cases hm : m ≤ (w r a).length
    · rw [Nat.sub_eq_zero_of_le hm, List.take_zero, Cascade.Withdrawal.Ledgers.EntryLedger.runOps_nil]
      exact prefix_ok hQ _ _ _ hp h (he ▸ ha) m
    · rw [List.take_of_length_le (by omega), he]
      exact ih a hc ha (fun r' h' => hl r' (List.mem_cons_of_mem _ h')) _

theorem path_ok {E ι O Y : Type} {t : ι → Set E → O} {Q : Set E → Prop} (x : Set E × Set E) :
    ∀ (σ : Tree ((Set E × Set E) × ι) O Y) (n : ℕ) (T : Set E) (Γ : Set (Set E × Set E)), x ∈ Γ →
      σ.WithinFrom (avail ι Q) (fun q i o => (i.1.1, cell (look t) q.2 i o)) (T, Γ) n →
      ∀ r' ∈ (σ.path (fun x i => look t i x) x).map Prod.fst, Q (after r' x)
  | .done _, _, _, _, _, _, r', h => by simp [Tree.path] at h
  | .ask _ _, 0, _, _, _, hw, _, _ => hw.elim
  | .ask i k, n+1, T, Γ, hx, hw, r', h => by
    simp only [Tree.path, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hw.1.2 x hx
    · exact path_ok x (k (look t i x)) n i.1.1 (cell (look t) Γ i (look t i x)) ⟨hx, rfl⟩ (hw.2 _) r' h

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
  exact chain_ok hQ x w l r ho h (path_ok x σ n T Γ hx hw) m

end Task
