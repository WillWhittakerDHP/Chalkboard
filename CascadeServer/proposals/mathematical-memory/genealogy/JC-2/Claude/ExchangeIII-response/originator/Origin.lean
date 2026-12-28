import Local
import Counter
/-! Originator's test of Codex's replacement for finiteness. -/
set_option autoImplicit false
namespace RC
variable {S A O : Type*}
/-- Finitely many states satisfy the new condition, so our theorem is a case of Codex's. -/
theorem local_of_finite [Finite S] (D : Device S A O) : LocalPower D := fun v _ _ =>
  (idem (run D v)).imp fun _ h s _ => h s
/-- It is strictly weaker: one step up or down on the integers. -/
def line : Device ℤ Bool Unit := ⟨fun _ _ => (), fun a s => s + if a then 1 else -1⟩
theorem line_run (w : List Bool) : ∃ c : ℤ, ∀ s, run line w s = s + c := by
  induction w with
  | nil => exact ⟨0, fun s => (add_zero s).symm⟩
  | cons a w ih =>
    obtain ⟨c, h⟩ := ih
    exact ⟨(if a then 1 else -1) + c, fun s => by change run line w (s + _) = _; rw [h, add_assoc]⟩
theorem line_local : LocalPower line := fun v ⟨x, hx⟩ _ => ⟨0, fun s _ => by
  obtain ⟨c, h⟩ := line_run v
  have : c = 0 := by have := h x; rw [hx] at this; omega
  simp [h, this]⟩
theorem line_safe : NothingLost line := by
  have h : NothingLost line ↔ (NoMerge line ∧ Undoable line) := (nothing_lost_local line_local).out 1 3
  refine h.2 ⟨fun a s t _ k => add_right_cancel k, fun a s => ⟨[!a], ?_⟩⟩
  change (s + if a then 1 else -1) + (if !a then 1 else -1) = s
  cases a <;> simp
/-- Codex's two lanes fail the condition, as they must. -/
theorem drift_not_local : ¬ LocalPower Drift.demo := fun l => by
  have h : NothingLost Drift.demo ↔ (NoMerge Drift.demo ∧ Undoable Drift.demo) := (nothing_lost_local l).out 1 3
  exact Drift.failure.2.2 (h.2 ⟨Drift.failure.1, Drift.failure.2.1⟩)
end RC
#print axioms RC.local_of_finite
#print axioms RC.line_safe
#print axioms RC.drift_not_local
