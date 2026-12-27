import CascadeMemory.Withdrawal.Supports.Nogoods
import CascadeMemory.Withdrawal.Survival.IrrelevantPremises
set_option autoImplicit false
namespace D2.P06
open Cascade.Support Cascade.Withdrawal Cascade.Withdrawal.Supports Cascade.Withdrawal.Survival

variable {X B ι : Type} {Γ : Set X} {prem : ι → X → Prop} {ρ : X → B} {A : Set B} {C Y : Set ι}

/-- `p` lies in some label member. -/
def LabelRelevant (Γ : Set X) (prem : ι → X → Prop) (ρ : X → B) (A : Set B) (C : Set ι) (p : ι) : Prop :=
  ∃ L, IsLabel Γ prem ρ A C L ∧ p ∈ L

/-- Striking `Y` changes no conclusion drawn from a consistent part of `C`, exactly when `Y` meets no label member. -/
theorem consistent_verdicts_iff (hc : MinComplete (Excluding Γ prem ρ A) C) :
    (∀ T ⊆ C, (fam Γ prem T).Nonempty → (Excludes Γ prem ρ A (T \ Y) ↔ Excludes Γ prem ρ A T)) ↔
      ∀ p ∈ Y, ¬ LabelRelevant Γ prem ρ A C p := by
  constructor
  · rintro h p hp ⟨L, hL, hpL⟩
    have hS := (isLabel_iff.1 hL).1
    exact hS.2.2 (L \ Y) ⟨Set.sdiff_subset, fun k => (k hpL).2 hp⟩ ((h L hL.1 hL.2.1).2 hL.2.2.1)
  · intro h T hT hne
    refine ⟨fun k => k.mono Set.sdiff_subset, fun k => ?_⟩
    obtain ⟨S, hST, hS⟩ := hc T hT k
    have hL : IsLabel Γ prem ρ A C S := isLabel_iff.2 ⟨⟨hST.trans hT, hS⟩, hne.mono (fam_anti hST)⟩
    exact Excludes.mono hS.1 (Set.subset_sdiff.2 ⟨hST, Set.disjoint_left.2 fun p hp hpY => h p hpY ⟨S, hL, hp⟩⟩)

/-- Dropping consistency: the condition is that `Y` meets no support. -/
theorem all_verdicts_iff (hc : MinComplete (Excluding Γ prem ρ A) C) :
    (∀ T ⊆ C, (Excludes Γ prem ρ A (T \ Y) ↔ Excludes Γ prem ρ A T)) ↔
      ∀ p ∈ Y, ¬ Relevant Γ prem ρ A C p := by
  constructor
  · rintro h p hp ⟨S, hS, hpS⟩
    exact hS.2.2 (S \ Y) ⟨Set.sdiff_subset, fun k => (k hpS).2 hp⟩ ((h S hS.1).2 hS.2.1)
  · intro h T hT
    have := sameFuture_sdiff_of_irrelevant hc h T
    have e : (C \ Y) ∩ T = T \ Y := by ext x; have := @hT x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rw [e, Set.inter_eq_right.2 hT] at this
    exact this

/-- The label is unchanged, on any catalogue. -/
theorem label_sdiff_iff (h : ∀ p ∈ Y, ¬ LabelRelevant Γ prem ρ A C p) (L : Set ι) :
    IsLabel Γ prem ρ A (C \ Y) L ↔ IsLabel Γ prem ρ A C L := by
  refine ⟨fun hL => ⟨hL.1.trans Set.sdiff_subset, hL.2⟩, fun hL => ⟨Set.subset_sdiff.2 ⟨hL.1, ?_⟩, hL.2⟩⟩
  exact Set.disjoint_left.2 fun p hp hpY => h p hpY ⟨L, hL, hp⟩

/-- If striking premises outside the label loses the conclusion, no consistent part of `C` (complete) ever gave it. -/
theorem lost_iff_only_contradiction (hc : MinComplete (Excluding Γ prem ρ A) C) :
    (∃ Y, (∀ p ∈ Y, ¬ LabelRelevant Γ prem ρ A C p) ∧ ¬ Excludes Γ prem ρ A (C \ Y)) ↔
      ¬ Excludes Γ prem ρ A ∅ ∧ ∀ T ⊆ C, Excludes Γ prem ρ A T → fam Γ prem T = ∅ := by
  constructor
  · rintro ⟨Y, hY, hn⟩
    refine ⟨fun h => hn (h.mono (Set.empty_subset _)), fun T hT hx => ?_⟩
    by_contra hne
    obtain ⟨S, hST, hS⟩ := hc T hT hx
    have hL : IsLabel Γ prem ρ A C S :=
      isLabel_iff.2 ⟨⟨hST.trans hT, hS⟩, (Set.nonempty_iff_ne_empty.2 hne).mono (fam_anti hST)⟩
    exact hn (Excludes.mono hS.1 ((label_sdiff_iff hY S).2 hL).1)
  · rintro ⟨h0, h⟩
    refine ⟨C, fun p _ ⟨L, hL, _⟩ => ?_, by simpa using h0⟩
    exact Set.not_nonempty_empty (h L hL.1 hL.2.2.1 ▸ hL.2.1)

/-- For a consistent `C` the two kinds of irrelevance agree. -/
theorem labelRelevant_iff_of_consistent (hne : (fam Γ prem C).Nonempty) (p : ι) :
    LabelRelevant Γ prem ρ A C p ↔ Relevant Γ prem ρ A C p :=
  exists_congr fun _ => and_congr_left fun _ => isLabel_iff.trans
    (and_iff_left_of_imp fun h => hne.mono (fam_anti h.1))

/-- Separation: two contradictory premises, conclusion "not both answers": no label at all, `true` is relevant,
striking it loses the conclusion. -/
theorem separation :
    let prem : Bool → Unit ⊕ Bool → Prop := fun i x => x = .inr i
    let ρ : Unit ⊕ Bool → Unit := fun _ => ()
    (∀ p, ¬ LabelRelevant Set.univ prem ρ Set.univ Set.univ p) ∧ Excludes Set.univ prem ρ Set.univ Set.univ ∧
      ¬ Excludes Set.univ prem ρ Set.univ (Set.univ \ {true}) := by
  intro prem ρ
  refine ⟨fun p ⟨L, hL, _⟩ => ?_, fun m hm _ => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := hL.2.1
    exact hL.2.2.1 m hm trivial
  · have h1 := hm.2 true trivial
    have h2 := hm.2 false trivial
    simp_all [prem]
  · refine h (.inr false) ⟨trivial, fun p hp => ?_⟩ trivial
    cases p
    · rfl
    · exact absurd rfl hp.2
end D2.P06
#print axioms D2.P06.consistent_verdicts_iff
#print axioms D2.P06.all_verdicts_iff
#print axioms D2.P06.lost_iff_only_contradiction
#print axioms D2.P06.labelRelevant_iff_of_consistent
#print axioms D2.P06.separation
