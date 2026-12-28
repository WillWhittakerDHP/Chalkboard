import CascadeMemory.State.Observation.ForgettingWords
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
/-! The replaced statements, word for word, from the new ones. -/
set_option autoImplicit false
namespace Cascade.State.Observation.ResetWords
open Inquiry.DisturbingTests.AdaptivePlans
variable {S A O : Type}
theorem old_class [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (exists_forgetting_class_iff act f).2 h
  refine ⟨w, ?_, hw⟩
  rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | h0
  · rw [h0] at hl; simp at hl; simp [hl]
  · have := Nat.pow_le_pow_right h0 (show 3 ≤ 4 by decide); omega
theorem old_word [Finite S] (act : A → S → S) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (exists_forgetting_word_iff act).2 h
  refine ⟨w, ?_, hw⟩
  generalize Nat.card S = n at hl
  rcases n with _ | t
  · simp at hl; simp [hl]
  · rw [Nat.add_sub_cancel, show (t + 1) ^ 2 + 3 - 2 * (t + 1) = t ^ 2 + 2 by
      have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
      omega] at hl
    nlinarith [sq_nonneg t]
end Cascade.State.Observation.ResetWords
namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
open _root_.Inquiry.Resolution Withdrawal.Ledgers.EntryLedger
theorem old_lasting {X E Y A : Type} {M : Model X E Y} {F : Set X} {f : X → A} (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
      Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) :
    ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * F.encard * (F.encard * F.encard) ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  obtain ⟨w, hl, hw⟩ := exists_lasting_partIssue_length_le hF hcl h
  refine ⟨w, ?_, hw⟩
  rw [← hF.cast_ncard_eq]
  have : w.length ≤ F.ncard * F.ncard * (F.ncard * F.ncard) := by
    rcases Nat.eq_zero_or_pos F.ncard with h0 | h0
    · simpa [h0] using hl
    · have := Nat.pow_le_pow_right h0 (show 3 ≤ 4 by decide)
      calc w.length ≤ F.ncard ^ 4 := hl.trans this
        _ = _ := by ring
  exact_mod_cast this
#print axioms old_lasting
end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
