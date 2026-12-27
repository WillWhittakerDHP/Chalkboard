import CompareB
/-! # Three consequences, in the form of NEW.md -/
set_option autoImplicit false
namespace B4.New

/-- 1. -/
theorem forget_cube {S A O : Type} [Finite S] (act : A → S → S) (f : S → O)
    (h : ∀ s s', ∃ w : List A, ∀ u, f ((w ++ u).foldl (fun z e => act e z) s) = f ((w ++ u).foldl (fun z e => act e z) s')) :
    ∃ w : List A, w.length ≤ (Nat.card S - 1) * (Nat.card S * (Nat.card S - 1) / 2) ∧
      ∀ s s' u, f ((w ++ u).foldl (fun z e => act e z) s) = f ((w ++ u).foldl (fun z e => act e z) s') := by
  simpa only [Nat.choose_two_right] using exists_reset_class (step := act) f h

/-- 2. -/
theorem greedy_cover {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Cascade.Choice.Transversal.Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) (hn : B.card ≤ P.card) :
    (l.length : ℝ) ≤ B.card * (1 + Real.log (P.card / B.card)) :=
  (Compare.greedy_length_le hl hB).trans_eq (by rw [allowance, ite_eq_right (not_lt.2 hn)])

open Cascade.Settling Cascade.Settling.Remedies in
/-- 3. -/
theorem wait_for_access {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι}
    {next : Q → ι → O → Q} {q : Q} {n W : ℕ} {Γ : Set X} {U : Set ι} (δ : Q → ι → ℕ)
    (h0 : ∀ q, ∀ i ∈ U, δ q i = 0 → i ∈ acc q)
    (h1 : ∀ q, ∀ i ∈ U, ∀ k, δ q i = k + 1 → ∃ j ∈ acc q, ∀ o, δ (next q j o) i ≤ k)
    (hW : ∀ q, ∀ i ∈ U, δ q i ≤ W) (h : Settleable R t U n Γ) :
    SettleableFrom R t acc next q (n * (W + 1)) Γ := from_of_wait δ h0 h1 hW h
end B4.New
#print axioms B4.New.forget_cube
#print axioms B4.New.greedy_cover
#print axioms B4.New.wait_for_access
#print axioms B4.Compare.forall_not_settleableFrom_iff
