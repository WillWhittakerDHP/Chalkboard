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
  have bdd : ∀ (σ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O ℕ) (S : Set ℕ),
      settles (· ≤ ·) t σ S → BddAbove S := by
    intro σ
    induction σ with
    | done y => intro S h; exact ⟨y, fun x hx => h x hx⟩
    | ask i k ih =>
      intro S h
      have : BddAbove (⋃ o, Cascade.Settling.cell t S i o) := by
        have := (Set.finite_univ (α := O)).bddAbove_biUnion (S := fun o => Cascade.Settling.cell t S i o)
        simpa using this.2 fun o _ => ih o _ (h o)
      exact this.mono fun x hx => Set.mem_iUnion.2 ⟨t i x, show x ∈ Cascade.Settling.cell t S i (t i x) from ⟨hx, rfl⟩⟩
  have iff : ∀ S : Set ℕ, Settleable (· ≤ ·) t A n S ↔ BddAbove S := by
    intro S
    constructor
    · rintro ⟨σ, _, h⟩; exact bdd σ S h
    · rintro ⟨b, hb⟩; exact ⟨.done b, trivial, fun x hx => hb hx⟩
  refine ⟨fun x => (iff _).2 (bddAbove_singleton), ?_, ?_⟩
  · rintro M ⟨⟨_, hM⟩, hmax⟩
    obtain ⟨b, hb⟩ := (iff _).1 hM
    have h1 : insert (b+1) M ≤ M := hmax ⟨Set.subset_univ _, (iff _).2 (BddAbove.insert (b+1) ⟨b, hb⟩)⟩ (Set.subset_insert _ _)
    have := hb (h1 (Set.mem_insert _ _))
    omega
  · rintro ⟨β, L, hL, hc⟩
    have const : ∀ x x', L x = L x' := by
      intro x x'
      let g : ℕ → ℕ := fun z => if z = x' then x else z
      have hg : ReportSuffices (· ≤ ·) t A n Set.univ g := by
        intro b
        refine (iff _).2 ⟨max b x', fun z hz => ?_⟩
        have h2 : g z = b := hz.2
        simp only [g] at h2
        split at h2 <;> omega
      refine hc ℕ g hg x trivial x' trivial ?_
      simp only [g, if_true]
      split <;> rfl
    obtain ⟨b, hb⟩ := (iff _).1 (hL (L 0))
    have := hb (show b+1 ∈ Cascade.Inquiry.Schema.OutcomeCells.cell Set.univ L (L 0) from ⟨trivial, const _ _⟩)
    omega

end Task

#print axioms Task.goal
