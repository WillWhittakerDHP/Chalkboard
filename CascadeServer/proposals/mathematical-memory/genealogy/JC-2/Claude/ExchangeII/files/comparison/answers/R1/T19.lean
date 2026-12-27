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

theorem bdd_of_settles [Finite O] {t : ι → ℕ → O}
    (σ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O ℕ) :
    ∀ Γ : Set ℕ, settles (· ≤ ·) t σ Γ → BddAbove Γ := by
  induction σ with
  | done y => exact fun Γ h => ⟨y, h⟩
  | ask i k ih =>
    intro Γ h
    choose b hb using fun o => ih o _ (h o)
    obtain ⟨N, hN⟩ := (Set.finite_range b).bddAbove
    exact ⟨N, fun x hx => (hb (t i x) ⟨hx, rfl⟩).trans (hN ⟨_, rfl⟩)⟩

theorem settleable_iff_bdd [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} {Γ : Set ℕ} :
    Settleable (· ≤ ·) t A n Γ ↔ BddAbove Γ :=
  ⟨fun ⟨σ, _, h⟩ => bdd_of_settles σ Γ h, fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩⟩

theorem goal {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ TopPart (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarseBest (· ≤ ·) t A n Set.univ L := by
  refine ⟨fun x => settleable_iff_bdd.2 bddAbove_singleton, fun M hM => ?_, ?_⟩
  · have hb := settleable_iff_bdd.1 hM.1.2
    obtain ⟨y, hy⟩ := hb
    have := hM.2 (y := insert (y + 1) M) ⟨Set.subset_univ _, settleable_iff_bdd.2 (BddAbove.insert _ ⟨y, hy⟩)⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _)
    have : y + 1 ≤ y := hy this
    omega
  · rintro ⟨β, L, hL, hc⟩
    have hconst : ∀ x, L x = L 0 := by
      intro x
      refine hc ℕ (fun y => if y = x then 0 else y) (fun c => settleable_iff_bdd.2 ⟨max c x, ?_⟩) x trivial 0 trivial
        (by simp)
      rintro y ⟨-, hy⟩
      dsimp only at hy
      split_ifs at hy with h
      · exact h ▸ le_max_right _ _
      · exact hy ▸ le_max_left _ _
    obtain ⟨y, hy⟩ := settleable_iff_bdd.1 (hL (L 0))
    have : y + 1 ≤ y := hy ⟨trivial, hconst _⟩
    omega

end Task
