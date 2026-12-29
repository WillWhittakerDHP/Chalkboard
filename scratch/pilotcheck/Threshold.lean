import CascadeMemory.Reference.Evaluator.BudgetThreshold

set_option autoImplicit false

namespace Cascade.Reference.Evaluator

open Cascade.Answer Cascade.Reference Cascade.Supplied Cascade.Frontier

theorem claim_c3aa9 (I : InputA) (F : SupplierFamily) (q : Question) (k : ℕ) :
    ∃ B, ∀ b, (B ≤ b → runFamily I F (.polar q) (some b) k = runFamily I F (.polar q) none k) ∧
      ((∃ v, runFamily I F (.polar q) (some b) k = some (.verdict v)) → B ≤ b) := by
  by_cases h : ∃ v, runFamily I F (.polar q) none k = some (.verdict v)
  · exact runFamily_threshold I F q k h
  · obtain ⟨B, hB⟩ := runFamily_budget_enough I F (.polar q)
    refine ⟨B, fun b => ⟨fun hb => hB b k hb, fun ⟨v, hv⟩ => absurd ⟨v, ?_⟩ h⟩⟩
    rw [← hB (max b B) k (le_max_right b B)]
    exact runFamily_mono I F q (le_max_left b B) le_rfl hv

theorem claim_cfcfa (I : InputA) (D : Decider) (Q : Query) :
    ∃ B, ∀ b, (B ≤ b → run I D Q (some b) = run I D Q none) ∧ ((∃ v, run I D Q (some b) = .verdict v) → B ≤ b) := by
  by_cases h : ∃ v, run I D Q none = .verdict v
  · exact run_threshold I D Q h
  · obtain ⟨B, hB⟩ := run_budget_enough I D Q
    refine ⟨B, fun b => ⟨fun hb => hB b hb, fun ⟨v, hv⟩ => absurd ⟨v, ?_⟩ h⟩⟩
    rw [← hB (max b B) (le_max_right b B)]
    exact run_mono I D Q (le_max_left b B) hv

theorem claim_c62ad {α : Type*} {S : α → Prop} {f : ℕ → α} {r : α} (hf : ∃ B, ∀ b, B ≤ b → f b = r)
    (hm : ∀ b b', b ≤ b' → S (f b) → f b' = f b) :
    ∃ B, ∀ b, (B ≤ b → f b = r) ∧ (S (f b) → B ≤ b) := by
  classical
  obtain ⟨C, hC⟩ := hf
  by_cases hex : ∃ b, S (f b)
  · refine ⟨Nat.find hex, fun b => ⟨fun hb => ?_, fun h => Nat.find_min' hex h⟩⟩
    have key : ∀ b, Nat.find hex ≤ b → f b = f (Nat.find hex) := fun b hb => hm _ _ hb (Nat.find_spec hex)
    rw [key b hb, ← key (max C (Nat.find hex)) (le_max_right _ _), hC _ (le_max_left _ _)]
  · exact ⟨C, fun b => ⟨hC b, fun h => absurd ⟨b, h⟩ hex⟩⟩

end Cascade.Reference.Evaluator
