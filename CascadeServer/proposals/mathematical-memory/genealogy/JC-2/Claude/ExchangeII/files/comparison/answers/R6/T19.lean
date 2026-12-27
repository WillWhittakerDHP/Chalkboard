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

theorem bdd_of_settles {ι O : Type} [Finite O] {t : ι → ℕ → O}
    (σ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O ℕ) :
    ∀ Γ : Set ℕ, settles (· ≤ ·) t σ Γ → BddAbove Γ := by
  induction σ with
  | done y => exact fun Γ h => ⟨y, h⟩
  | ask i k ih =>
    intro Γ h
    have h1 : Γ ⊆ ⋃ o ∈ (Set.univ : Set O), cell t Γ i o :=
      fun x hx => Set.mem_biUnion (Set.mem_univ (t i x)) ⟨hx, rfl⟩
    exact ((Set.finite_univ.bddAbove_biUnion).2 fun o _ => ih o _ (h o)).mono h1

theorem goal {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ} :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ TopPart (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarseBest (· ≤ ·) t A n Set.univ L := by
  have bdd : ∀ Γ : Set ℕ, Settleable (· ≤ ·) t A n Γ → BddAbove Γ :=
    fun Γ ⟨σ, _, hs⟩ => bdd_of_settles σ Γ hs
  have mk : ∀ Γ : Set ℕ, BddAbove Γ → Settleable (· ≤ ·) t A n Γ :=
    fun Γ ⟨b, hb⟩ => ⟨.done b, trivial, fun x hx => hb hx⟩
  refine ⟨fun x => mk _ (bddAbove_singleton), ?_, ?_⟩
  · intro M hM
    obtain ⟨b, hb⟩ := bdd M hM.1.2
    have h1 : insert (b + 1) M ⊆ M :=
      hM.2 ⟨Set.subset_univ _, mk _ ((bdd M hM.1.2).insert _)⟩ (Set.subset_insert _ _)
    have := hb (h1 (Set.mem_insert _ _))
    omega
  · rintro ⟨β, L, hL, hc⟩
    have const : ∀ a b : ℕ, L a = L b := by
      intro a b
      let g : ℕ → ℕ := fun x => if x = b then a else x
      have hg : ReportSuffices (· ≤ ·) t A n Set.univ g := by
        intro c
        refine mk _ (BddAbove.mono (t := ({c, b} : Set ℕ)) ?_ (Set.toFinite _).bddAbove)
        rintro x ⟨_, hx⟩
        change (if x = b then a else x) = c at hx
        split at hx
        · exact Or.inr ‹_›
        · exact Or.inl hx
      exact hc ℕ g hg a trivial b trivial (by simp [g])
    have h := bdd _ (hL (L 0))
    obtain ⟨m, hm⟩ := h
    have : m + 1 ≤ m := hm ⟨trivial, const _ _⟩
    omega

end Task
#print axioms Task.goal
