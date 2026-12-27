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

theorem bounded_of_tree {ι O : Type} [Finite O] {t : ι → ℕ → O} :
    ∀ (σ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O ℕ) (S : Set ℕ),
      Cascade.Settling.settles (· ≤ ·) t σ S → ∃ B, ∀ x ∈ S, x ≤ B
  | .done y, S, h => ⟨y, h⟩
  | .ask i k, S, h => by
    have := fun o => bounded_of_tree (k o) _ (h o)
    choose B hB using this
    obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
    exact ⟨M, fun x hx => le_trans (hB (t i x) x ⟨hx, rfl⟩) (hM ⟨_, rfl⟩)⟩

theorem goal {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ TopPart (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarseBest (· ≤ ·) t A n Set.univ L := by
  have small : ∀ (S : Set ℕ) (B : ℕ), (∀ x ∈ S, x ≤ B) → Settleable (· ≤ ·) t A n S :=
    fun S B h => ⟨.done B, trivial, h⟩
  have bdd : ∀ S, Settleable (· ≤ ·) t A n S → ∃ B, ∀ x ∈ S, x ≤ B := by
    rintro S ⟨σ, -, hs⟩
    exact bounded_of_tree σ S hs
  refine ⟨fun x => small _ x (fun y hy => le_of_eq hy), ?_, ?_⟩
  · rintro M ⟨⟨-, hM⟩, hmax⟩
    obtain ⟨B, hB⟩ := bdd M hM
    have h1 : {x | x ≤ B+1} ⊆ M :=
      hmax ⟨Set.subset_univ _, small _ (B+1) (fun x hx => hx)⟩ (fun x hx => Nat.le_succ_of_le (hB x hx))
    have := hB _ (h1 (show B+1 ≤ B+1 from le_rfl))
    omega
  · rintro ⟨β, L, hL, hc⟩
    obtain ⟨B, hB⟩ := bdd _ (hL (L 0))
    let g : ℕ → ℕ := fun x => if x = B+1 then 0 else x
    have hg : ReportSuffices (· ≤ ·) t A n Set.univ g := by
      intro b
      refine small _ (max b (B+1)) ?_
      rintro x ⟨-, hx⟩
      by_cases h : x = B+1
      · omega
      · simp only [g, if_neg h] at hx; omega
    have e : g 0 = g (B+1) := by simp [g]
    have := hc ℕ g hg 0 trivial (B+1) trivial e
    have := hB (B+1) ⟨trivial, this.symm⟩
    omega

end Task
