import Further
import CascadeMemory.Choice.Transversal.FiniteSubchoices
import CascadeMemory.Support.Additivity.FaultModes
/-! B1's consequences 1 and 3 from theorems the corpus already has. -/
set_option autoImplicit false
namespace N1
open Acts Cascade.Choice.Transversal Cascade.Support.Additivity
theorem enough_iff {X E O : Type} {t : E → X → O} {I : Set (Set X)} {J : Set E} {Γ : Set X} : Sufficient I t J Γ ↔ Enough t J Γ I :=
  forall₂_congr fun x _ => by rw [post_joint]; rfl
/-- `exists_enough_card` is the corpus's `exists_sufficient_card_lt`. -/
theorem exists_enough_card' {X E O : Type} {t : E → X → O} {I : Set (Set X)} {Γ : Finset X} {n : ℕ} (hn : Γ.card ≤ n + 1)
    (h : ∀ P ⊆ (Γ : Set X), P.Nonempty → (∀ e, ∀ x ∈ P, ∀ y ∈ P, t e x = t e y) → P ∈ I) :
    ∃ w : List E, w.length ≤ n ∧ Enough t {e | e ∈ w} (Γ : Set X) I := by
  obtain rfl | hne := Γ.eq_empty_or_nonempty
  · exact ⟨[], Nat.zero_le _, fun x hx => by simp at hx⟩
  obtain ⟨K, -, hc, hK⟩ := Compactness.exists_sufficient_card_lt (I := I) (t := t) (J := Set.univ) Γ.finite_toSet hne
    fun x hx => h _ (fun _ h => h.1) ⟨x, hx, fun _ _ => rfl⟩ fun e a ha b hb => (ha.2 e trivial).trans (hb.2 e trivial).symm
  rw [Set.ncard_coe_finset] at hc
  exact ⟨K.toList, by rw [Finset.length_toList]; omega, by simpa using enough_iff.1 hK⟩
/-- `withstands_iff` is the corpus's count of least faults, for the cases `(x, y)` and the grounds "test `i` reads alike". -/
theorem withstands' {ι X O Z : Type} [DecidableEq ι] (t : ι → X → O) (q : X → Z) (C : Finset ι) (k : ℕ) :
    (∀ W : Finset ι, W.card ≤ k → ∀ x y, (∀ i ∈ C \ W, t i x = t i y) → q x = q y) ↔
      ∀ x y, q x ≠ q y → k < (leastFaults (fun i => {p : X × X | t i p.1 = t i p.2}) id C (x, y)).card := by
  have h := established_iff_withdrawals (fun i => {p : X × X | t i p.1 = t i p.2}) id {p | q p.1 = q p.2} Function.injective_id k C
  rw [established_iff_lt_leastFaults fun _ _ _ _ _ => trivial] at h
  refine Iff.trans ?_ (h.symm.trans ?_)
  · exact ⟨fun k W hW p => k W hW p.1 p.2, fun k W hW x y => k W hW (x, y)⟩
  · exact ⟨fun k x y hn => k (x, y) hn trivial, fun k p hn _ => k p.1 p.2 hn⟩
end N1
#print axioms N1.withstands'
#print axioms N1.exists_enough_card'
open Finset in
#check @Cascade.Support.Additivity.established_iff_lt_leastFaults
#check @Cascade.Support.Additivity.established_iff_withdrawals
#check @Cascade.Support.Additivity.mem_leastFaults
