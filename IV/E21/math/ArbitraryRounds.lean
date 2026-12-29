import CascadeMemory.MinimalFailure.Fit.ClosedConstraints
import CascadeMemory.MinimalFailure.Fit.WitnessSize
import CascadeMemory.MinimalFailure.Fit.Offsets

/-!
# Witness size for arbitrary sets of rounds

A non-fitting record has a finite non-fitting part under the stated topological
conditions. A bound for minimal finite failures then applies to the whole issue.
The hypothesis chosen on each small part can vary. The conclusion gives one
hypothesis and one parameter for all the rounds. The tolerance bound is sharp
uniformly over records, already on a finite example.
-/
set_option autoImplicit false

namespace Cascade.MinimalFailure

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.Issues.ObstructionBreaking

variable {ι P X : Type} {C : P → ι → Set X}

theorem kWitnessed_fitR_of_finite_failure [DecidableEq ι] (N : ℕ)
    (hf : ∀ R : Set ι, (∀ p, ¬ SetPFits C p R) →
      ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ Fits C S)
    (hm : ∀ S, MinFail C S → S.card ≤ N) :
    KWitnessed N (mentionSome (fitR C)) := by
  classical
  intro R hsmall
  by_contra bad
  obtain ⟨S, hSR, hS⟩ := hf R fun p ⟨x,hx⟩ => bad ⟨(p,x),hx⟩
  obtain ⟨T,hTS,hcard,hT⟩ := (minFail_card_le_iff N).1 hm S hS
  apply hT
  apply (fits_iff_mem_mentionSome C T).2
  apply hsmall _ ((Finset.coe_subset.2 hTS).trans hSR)
  simpa using hcard

theorem kWitnessed_fitR_of_isClosed_isCompact [TopologicalSpace X] [Fintype P]
    (hcl : ∀ p i, IsClosed (C p i)) (hcpt : ∀ p i, IsCompact (C p i))
    (hw : P → ℕ) (hH : ∀ p, HellyWitness C p (hw p)) :
    KWitnessed (∑ p, hw p) (mentionSome (fitR C)) := by
  classical
  exact kWitnessed_fitR_of_finite_failure _
    (fun _ => finite_failure_of_isClosed_isCompact (fun p i _ => hcl p i) (fun p i _ => hcpt p i))
    (fun _ h => card_le_sum_helly hw hH h)

theorem tol_kWitnessed [Fintype P] (d : ι → P → ℝ) :
    KWitnessed (2 * Fintype.card P) (mentionSome (fitR (tolC d))) := by
  classical
  exact kWitnessed_fitR_of_finite_failure _
    (fun _ => finite_failure_of_isClosed_isCompact (fun _ _ _ => isClosed_Icc) (fun _ _ _ => isCompact_Icc))
    (fun _ h => tol_minFail_card_le d h)

theorem tolSharp_kWitnessed_iff (m N : ℕ) :
    KWitnessed N (mentionSome (fitR (tolC (tolSharp m)))) ↔ 2 * m ≤ N := by
  constructor
  · intro h
    obtain ⟨hm, hc⟩ := tol_sharp m
    rw [← hc]
    exact (kWitnessed_fitR_iff N).1 h _ hm
  · intro h
    exact (tol_kWitnessed (tolSharp m)).mono (by simpa using h)

end Cascade.MinimalFailure
