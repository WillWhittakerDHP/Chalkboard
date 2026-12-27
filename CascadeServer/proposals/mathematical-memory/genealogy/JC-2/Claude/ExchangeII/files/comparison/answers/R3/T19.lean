import CascadeMemory.Settling.Remedies.ReportSufficiency

set_option autoImplicit false

namespace Task

open Cascade.Settling Cascade.Settling.Remedies

variable {X Y ι O : Type}

def TopPart (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) (S : Set X) : Prop :=
  Maximal (fun S' : Set X => S' ⊆ Γ ∧ Settleable R t A n S') S

def CoarseBest (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) {β : Type} (L : X → β) : Prop :=
  ReportSuffices R t A n Γ L ∧
    ∀ (γ : Type) (g : X → γ), ReportSuffices R t A n Γ g → ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x'

theorem bdd_of_settleable [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} {Γ : Set ℕ}
    (h : Settleable (· ≤ ·) t A n Γ) : ∃ M, ∀ x ∈ Γ, x ≤ M := by
  induction n generalizing Γ with
  | zero => exact (settleable_zero_iff ..).1 h
  | succ n ih =>
    obtain h | ⟨i, -, h⟩ := (settleable_succ_iff ..).1 h
    · exact h
    · choose N hN using fun o => ih (h o)
      obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
      exact ⟨M, fun x hx => (hN (t i x) x ⟨hx, rfl⟩).trans (hM ⟨_, rfl⟩)⟩

theorem settleable_of_bdd {t : ι → ℕ → O} {A : Set ι} {n : ℕ} {Γ : Set ℕ}
    (M : ℕ) (h : ∀ x ∈ Γ, x ≤ M) : Settleable (· ≤ ·) t A n Γ := ⟨.done M, trivial, h⟩

theorem goal {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ TopPart (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarseBest (· ≤ ·) t A n Set.univ L := by
  classical
  refine ⟨fun x => settleable_of_bdd x (by simp), ?_, ?_⟩
  · rintro S ⟨⟨-, hS⟩, hmax⟩
    obtain ⟨M, hM⟩ := bdd_of_settleable hS
    have := hmax (y := insert (M + 1) S) ⟨Set.subset_univ _, settleable_of_bdd (M + 1) (by
      rintro x (rfl | hx)
      · exact le_rfl
      · exact (hM x hx).trans (Nat.le_succ M))⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact absurd (hM _ this) (by omega)
  · rintro ⟨β, L, hL, hc⟩
    have hb : ∀ b, ∃ M, ∀ x, L x = b → x ≤ M := fun b =>
      (bdd_of_settleable (hL b)).imp fun M hM x hx => hM x ⟨trivial, hx⟩
    choose N hN using hb
    have key : ∀ x, L x = L 0 := fun x => by
      refine hc β (fun y => if L y = L x then L 0 else L y) (fun b => ?_) x trivial 0 trivial (by simp)
      refine settleable_of_bdd (max (N b) (N (L x))) ?_
      rintro y ⟨-, hy⟩
      by_cases h : L y = L x
      · exact (hN _ y h).trans (le_max_right _ _)
      · simp only [h, if_false] at hy
        exact (hN _ y hy).trans (le_max_left _ _)
    exact absurd (hN (L 0) (N (L 0) + 1) (key _)) (by omega)

end Task
