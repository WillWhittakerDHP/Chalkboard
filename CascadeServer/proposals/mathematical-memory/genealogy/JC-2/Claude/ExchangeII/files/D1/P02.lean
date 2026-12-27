import CascadeMemory.Support.Resolution.ObstructionCatalogue
set_option autoImplicit false
namespace P02
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures
open Cascade.Support.Resolution.ObstructionCatalogue Cascade.Support.Transversals
variable {M A P : Type} {R : M → A → Prop} {base : Set M} {prem : P → M → Prop}

/-- A withdrawal leaves no common response iff it contains everything violated by the members of one obstruction. -/
theorem unresolved_diff_iff (hc : ObsComplete (mentionSome R) base) (C D : Set P) :
    fam base prem (C \ D) ∉ mentionSome R ↔
      ∃ O ∈ Obs (mentionSome R) base, ⋃ m ∈ O, viol prem C m ⊆ D := by
  rw [resolves_iff_hits R base prem hc, ← obsExcludes_iff_hits, not_excludes_diff_iff]
  simp [viol_obsPrem]

theorem encard_biUnion_le {O : Set M} (f : M → Set P) {r k : ℕ} (hO : O.encard ≤ k)
    (hr : ∀ m ∈ O, (f m).encard ≤ r) : (⋃ m ∈ O, f m).encard ≤ (k * r : ℕ) := by
  have hf : O.Finite := Set.finite_of_encard_le_coe hO
  have key : (⋃ m ∈ O, f m).encard ≤ O.encard * r := by
    clear hO
    induction O, hf using Set.Finite.induction_on with
    | empty => simp
    | @insert a s ha _ ih =>
      rw [Set.biUnion_insert, Set.encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
      exact (Set.encard_union_le _ _).trans (add_le_add (hr a (by simp))
        (ih fun m hm => hr m (by simp [hm])))
  exact key.trans (by push_cast; gcongr)

/-- If obstructions have at most `k` members and each situation violates at most `r` premises, then some `k * r`
withdrawals destroy every response, whatever the stock of premises. -/
theorem exists_fatal_withdrawal (hc : ObsComplete (mentionSome R) base) (hb : base ∉ mentionSome R) {k r : ℕ}
    (hk : ∀ O ∈ Obs (mentionSome R) base, O.encard ≤ k) {C : Set P}
    (hr : ∀ m ∈ base, (viol prem C m).encard ≤ r) :
    ∃ D ⊆ C, D.encard ≤ (k * r : ℕ) ∧ fam base prem (C \ D) ∉ mentionSome R := by
  obtain ⟨O, hO, hob⟩ := hc base subset_rfl hb
  refine ⟨⋃ m ∈ O, viol prem C m, Set.iUnion₂_subset fun m _ p hp => hp.1,
    encard_biUnion_le _ (hk O ⟨hO, hob⟩) fun m hm => hr m (hO hm), ?_⟩
  exact (unresolved_diff_iff hc C _).2 ⟨O, ⟨hO, hob⟩, subset_rfl⟩

/-- The bound is attained for all `k`, `r`: response `a` suits all situations but `a`, and `r` premises exclude each. -/
theorem sharp (k r : ℕ) (D : Set (Fin k × Fin r)) :
    (∀ m : Fin k, (viol (fun (p : Fin k × Fin r) m => p.1 ≠ m) Set.univ m).encard = r) ∧
    (fam Set.univ (fun (p : Fin k × Fin r) m => p.1 ≠ m) (Set.univ \ D) ∉ mentionSome (fun m a : Fin k => m ≠ a) ↔
      D = Set.univ) ∧ (Set.univ : Set (Fin k × Fin r)).encard = (k * r : ℕ) := by
  refine ⟨fun m => ?_, ?_, by simp [Set.encard_univ]⟩
  · have : viol (fun (p : Fin k × Fin r) m => p.1 ≠ m) Set.univ m = Set.range (fun j : Fin r => (m, j)) := by
      ext ⟨i, j⟩; simp [viol, eq_comm]
    rw [this, ← Set.image_univ, Function.Injective.encard_image (fun a b h => by simpa using h)]
    simp [Set.encard_univ]
  · simp only [mentionSome, fam, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_sdiff, not_exists, not_forall]
    constructor
    · intro h
      ext ⟨i, j⟩
      obtain ⟨m, hm, e⟩ := h i
      have e : m = i := not_not.1 e
      subst e
      simp only [Set.mem_univ, iff_true]
      by_contra hD
      exact hm _ hD rfl
    · rintro rfl a
      exact ⟨a, fun p hp => (hp trivial).elim, fun h => h rfl⟩
end P02
#print axioms P02.unresolved_diff_iff
#print axioms P02.exists_fatal_withdrawal
#print axioms P02.sharp
