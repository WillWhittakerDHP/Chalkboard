import Reduction
import Inquiry1
import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel
import CascadeMemory.Withdrawal.FiniteReasons
import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests

/-!
# Reduction outside inquiry
Definitions are taken from the corpus; none of the theorems recovered here is used.
-/

set_option autoImplicit false

namespace C2

/-! ## 5. Forcing a target (`ChoiceSystem.Predecessor`) -/

section Choice
open Cascade.ChoiceSystem.Predecessor
variable {S C T D : Type} (M : ChoiceSys S C) {A : Set S} {s : S}

def moves : Red S := fun s U => s ∈ M.adm ∧ ∃ c, M.en s c ∧ U = M.resp s c

theorem mem_lfp_toward_iff_cov : s ∈ (toward M A).lfp ↔ Cov (moves M) A s := by
  constructor
  · refine fun h => OrderHom.lfp_le (toward M A) (a := {s | Cov (moves M) A s}) ?_ h
    rintro s (h | ⟨ha, c, hc, hr⟩)
    · exact .done h
    · exact Cov.step _ ⟨ha, c, hc, rfl⟩ hr
  · intro h
    induction h with
    | done h => rw [← OrderHom.map_lfp]; exact .inl h
    | step U hU _ ih =>
      obtain ⟨ha, c, hc, rfl⟩ := hU
      rw [← OrderHom.map_lfp]
      exact .inr ⟨ha, c, hc, ih⟩

/-- Recovers `notMem_lfp_toward_iff` (`FiniteObstacles`, not imported). -/
theorem notMem_lfp_toward_iff' : s ∉ (toward M A).lfp ↔
    ∃ D : Set S, s ∈ D ∧ Disjoint D A ∧ ∀ s ∈ D, s ∈ M.adm → ∀ c, M.en s c → (M.resp s c ∩ D).Nonempty := by
  rw [mem_lfp_toward_iff_cov, not_cov_iff]
  refine exists_congr fun D => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s _ => ?_
  exact ⟨fun h ha c hc => h _ ⟨ha, c, hc, rfl⟩, fun h U ⟨ha, c, hc, e⟩ => e ▸ h ha c hc⟩

/-- Recovers `mem_lfp_toward_finite` (`FiniteObstacles`, not imported): its hypothesis says that `moves` is finitary. -/
theorem mem_lfp_toward_finite' (h : ∀ s ∈ M.adm, ∀ c, M.en s c →
      ∃ c', M.en s c' ∧ (M.resp s c').Finite ∧ M.resp s c' ⊆ M.resp s c)
    {A : Set S} {s : S} (hs : s ∈ OrderHom.lfp (toward M A)) :
    ∃ T ⊆ A, T.Finite ∧ s ∈ OrderHom.lfp (toward M T) := by
  simp only [mem_lfp_toward_iff_cov] at *
  refine hs.finite ?_
  rintro s _ ⟨ha, c, hc, rfl⟩
  obtain ⟨c', hc', hf, hr⟩ := h s ha c hc
  exact ⟨_, hr, hf, ha, c', hc', rfl⟩

/-- New for that module: forcing one target, and from there another, forces the other. -/
theorem lfp_toward_trans {B : Set S} (hs : s ∈ (toward M A).lfp) (h : A ⊆ (toward M B).lfp) :
    s ∈ (toward M B).lfp := by
  rw [mem_lfp_toward_iff_cov] at *
  exact hs.trans fun g hg => (mem_lfp_toward_iff_cov M).1 (h hg)

end Choice

/-! ## 6. What the corpus already had, and a parent that fails -/

section Failed
open Cascade.Withdrawal.FiniteReasons

/-- The reductions of a monotone operator settle what `FiniteReasons.reach` reaches: as a closure the parent was
already there, unused by the modules above. -/
theorem mem_reach_iff_cov {α : Type} (F : Set α →o Set α) (A : Set α) (s : α) :
    s ∈ reach F A ↔ Cov (fun s U => s ∈ F U) A s := by
  constructor
  · refine fun h => OrderHom.lfp_le _ (a := {s | Cov (fun s U => s ∈ F U) A s}) ?_ h
    rintro s (h | h)
    · exact .done h
    · exact Cov.step _ h fun _ h => h
  · intro h
    induction h with
    | done h => exact union_subset_reach F A (.inl h)
    | step U hU _ ih => exact union_subset_reach F A (.inr (F.mono ih hU))

open Cascade.Inquiry.DisturbingTests.AdaptivePlans in
/-- Rejected parent: "local reductions need no choice as they go".  Here the tests are local and a strategy finds the
answer, and no list does.  (The last two facts are `IndexThenTest.adaptive_not_fixed`.) -/
theorem local_not_fixed : Local (tracks IndexThenTest.model) ∧
    IndexThenTest.model.adaptive (disagreements (fun _ => True) Prod.snd) ∧
      ¬ IndexThenTest.model.fixed (disagreements (fun _ => True) Prod.snd) :=
  ⟨tracks_local_of_no_effect fun _ _ => rfl, ⟨_, IndexThenTest.adaptive_not_fixed.1⟩, IndexThenTest.adaptive_not_fixed.2⟩

end Failed

end C2

#print axioms C2.notMem_lfp_toward_iff'
#print axioms C2.mem_lfp_toward_finite'
#print axioms C2.lfp_toward_trans
#print axioms C2.mem_reach_iff_cov
#print axioms C2.local_not_fixed
