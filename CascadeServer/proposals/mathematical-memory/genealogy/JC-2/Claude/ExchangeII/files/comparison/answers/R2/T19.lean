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

theorem goal {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ TopPart (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarseBest (· ≤ ·) t A n Set.univ L := by
  have bdd : ∀ (σ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O ℕ) (Γ : Set ℕ),
      settles (· ≤ ·) t σ Γ → ∃ B, ∀ x ∈ Γ, x ≤ B := by
    intro σ
    induction σ with
    | done y => exact fun Γ h => ⟨y, h⟩
    | ask i k ih =>
      intro Γ h
      choose f hf using fun o => ih o _ (h o)
      obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
      exact ⟨N, fun x hx => (hf (t i x) x ⟨hx, rfl⟩).trans (hN ⟨_, rfl⟩)⟩
  have ok : ∀ (B : ℕ) (Γ : Set ℕ), (∀ x ∈ Γ, x ≤ B) → Settleable (· ≤ ·) t A n Γ :=
    fun B Γ h => ⟨.done B, trivial, h⟩
  refine ⟨fun x => ok x _ (by simp), ?_, ?_⟩
  · rintro M ⟨⟨-, σ, -, hs⟩, hmax⟩
    obtain ⟨B, hB⟩ := bdd σ M hs
    have h := hmax (y := insert (B + 1) M) ⟨Set.subset_univ _, ok (B + 1) _ (by
      rintro x (rfl | hx)
      · exact le_rfl
      · exact (hB x hx).trans (Nat.le_succ B))⟩ (Set.subset_insert _ _)
    exact absurd (hB (B + 1) (h (Set.mem_insert _ _))) (by omega)
  · rintro ⟨β, L, h1, h2⟩
    obtain ⟨σ, -, hs⟩ := h1 (L 0)
    obtain ⟨B, hB⟩ := bdd σ _ hs
    have := h2 ℕ (fun x => if x ≤ B + 1 then 0 else x) (fun c => ok (max c (B + 1)) _ (by
      rintro x ⟨-, hx⟩
      dsimp only at hx
      split_ifs at hx with h
      · exact h.trans (le_max_right _ _)
      · exact hx.le.trans (le_max_left _ _))) (B + 1) trivial 0 trivial (by simp)
    exact absurd (hB (B + 1) ⟨trivial, this⟩) (by omega)

end Task

#print axioms Task.goal
