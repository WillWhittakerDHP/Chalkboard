import CascadeMemory.Support.Resolution.ObstructionCatalogue
import CascadeMemory.Withdrawal.Survival.IrrelevantPremises
set_option autoImplicit false
namespace D2.P08
open Inquiry.Resolution Cascade.Support Cascade.Withdrawal Cascade.Withdrawal.Survival
open Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures
open Cascade.Support.Resolution.ObstructionCatalogue

variable {M A P : Type}

/-- Resolution survives the withdrawal of premises that lie in no minimal hitting set of the obstructions. -/
theorem resolves_sdiff (R : M → A → Prop) {base : Set M} (hc : ObsComplete (mentionSome R) base)
    (prem : P → M → Prop) {C Y : Set P} (hC : C.Finite)
    (hY : ∀ p ∈ Y, ¬ Relevant (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ C p) (Z : Set P) :
    fam base prem ((C \ Y) \ Z) ∈ mentionSome R ↔ fam base prem (C \ Z) ∈ mentionSome R := by
  rw [← obsExcludes_iff R base prem hc, ← obsExcludes_iff R base prem hc]
  exact sameFuture_iff_sdiff.1 (sameFuture_sdiff_of_irrelevant (minComplete_of_finite _ hC) hY) Z

/-- It is safe on every subfamily exactly when every unresolved subfamily contains an obstruction; one premise suffices
to see a failure. -/
theorem obsComplete_iff_safe (R : M → A → Prop) (base : Set M) :
    ObsComplete (mentionSome R) base ↔
      ∀ Δ ⊆ base, ∀ (prem : Unit → M → Prop) (C Y : Set Unit),
        (∀ p ∈ Y, ¬ Relevant (Obs (mentionSome R) Δ) (obsPrem prem) (fun _ => ()) Set.univ C p) →
        fam Δ prem C ∈ mentionSome R → fam Δ prem (C \ Y) ∈ mentionSome R := by
  constructor
  · intro hc Δ hΔ prem C Y hY h
    have hc' : ObsComplete (mentionSome R) Δ := fun T hT => hc T (hT.trans hΔ)
    have := resolves_sdiff R hc' prem C.toFinite hY ∅
    simp only [Set.sdiff_empty] at this
    exact this.2 h
  · intro h T hT hTn
    by_contra hno
    push Not at hno
    have hx : ∀ S : Set Unit, Excludes (Obs (mentionSome R) T) (obsPrem fun _ _ => False) (fun _ => ()) Set.univ S :=
      fun S => (obsExcludes_iff_hits R T _ S).2 fun O hO hob => absurd hob (hno O hO)
    have hA : ∃ a : A, True := by
      by_contra hA
      push Not at hA
      exact hno ∅ (Set.empty_subset _) ⟨fun ⟨a, _⟩ => hA a, fun U hU => absurd (Set.empty_subset U) hU.2⟩
    obtain ⟨a, -⟩ := hA
    have := h T hT (fun _ _ => False) Set.univ Set.univ
      (fun p _ ⟨S, hS, hp⟩ => hS.2.2 ∅ ⟨Set.empty_subset _, fun k => k hp⟩ (hx ∅))
      ⟨a, fun m hm => (hm.2 () trivial).elim⟩
    rw [Set.sdiff_self, fam_empty_premises] at this
    exact hTn this

/-- Failure: situations `ℕ`, a response is an upper bound, one premise "at most five". -/
theorem failure :
    let R : ℕ → ℕ → Prop := fun m a => m ≤ a
    let prem : Unit → ℕ → Prop := fun _ m => m ≤ 5
    (∀ p, ¬ Relevant (Obs (mentionSome R) Set.univ) (obsPrem prem) (fun _ => ()) Set.univ Set.univ p) ∧
      fam Set.univ prem Set.univ ∈ mentionSome R ∧ fam Set.univ prem (Set.univ \ Set.univ) ∉ mentionSome R := by
  intro R prem
  refine ⟨fun p ⟨S, hS, hp⟩ => hS.2.2 ∅ ⟨Set.empty_subset _, fun k => k hp⟩ ?_, ⟨5, fun m hm => hm.2 () trivial⟩, ?_⟩
  · exact (obsExcludes_iff_hits R Set.univ prem ∅).2 fun O _ hO =>
      absurd hO (Cascade.Support.Resolution.Examples.UnboundedObstructions.no_obstruction O)
  · rw [Set.sdiff_self, fam_empty_premises]
    exact Cascade.Support.Resolution.Examples.UnboundedObstructions.univ_not_resolves
end D2.P08
#print axioms D2.P08.resolves_sdiff
#print axioms D2.P08.obsComplete_iff_safe
#print axioms D2.P08.failure
