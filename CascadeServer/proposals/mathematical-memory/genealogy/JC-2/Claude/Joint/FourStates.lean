import Remembered
/-! Codex's four-state example (comment 8135283343), with the record alone and with the last deed remembered. `false` is a, `true` is b. -/
set_option autoImplicit false
namespace Joint.Four
def step : Unit → Fin 4 → Fin 4 := fun _ => ![0, 3, 0, 1]
def ok : Fin 4 → Bool → Bool := ![fun y => !y, fun y => !y, fun y => y, fun _ => true]
def A (s : Fin 4) : Set Bool := {y | ok s y = true}
/-- One tree serves both starts and keeps its deed while right: b first, then always a. -/
def tree : List Unit → Bool := fun w => w.isEmpty
theorem shared : ∀ s ∈ ({2, 3} : Set (Fin 4)), ∀ w, tree w ∈ A (run step w s) := by
  have a : ∀ w : List Unit, ok (run step w 0) false = true ∧ ok (run step w 1) false = true ∧ ok (run step w 3) false = true := by
    intro w; induction w with
    | nil => decide
    | cons e w ih => exact ⟨ih.1, ih.2.2, ih.2.1⟩
  rintro s (rfl | rfl) (_ | ⟨e, w⟩)
  · exact (by decide : ok 2 true = true)
  · exact (a w).1
  · exact (by decide : ok 3 true = true)
  · exact (a w).2.1
theorem shared_keeps : ∀ s ∈ ({2, 3} : Set (Fin 4)), ∀ w e, tree w ∈ A (run step (w ++ [e]) s) → tree (w ++ [e]) = tree w := by
  rintro s (rfl | rfl) (_ | ⟨e', w⟩) e h
  · exact absurd h (by change ¬ ok 0 true = true; decide)
  · rfl
  · exact absurd h (by change ¬ ok 1 true = true; decide)
  · rfl
/-- **Codex's claim**: no record that updates itself can merge the two starts, if every state may be a start; -/
theorem autonomous (R : Setoid (Fin 4)) (h : R 2 3) : ¬ Serves step Set.univ A R := by
  rintro ⟨u, f, h1, h2⟩
  have h01 : R 0 1 := u () 2 3 h
  have h03 : R 0 3 := u () 0 1 h01
  have e : f 2 = f 0 := h1 2 0 (R.trans h (R.symm h03))
  have a : ok 2 (f 2) = true := h2 2 trivial []
  have b : ok 0 (f 0) = true := h2 0 trivial []
  rw [e] at a; revert a b; cases f 0 <;> decide
/-- nor if only those two are. -/
theorem autonomous' (R : Setoid (Fin 4)) (h : R 2 3) : ¬ Serves step {2, 3} A R := by
  rintro ⟨u, f, h1, h2⟩
  have h01 : R 0 1 := u () 2 3 h
  have h03 : R 0 3 := u () 0 1 h01
  have e : f 2 = f 0 := h1 2 0 (R.trans h (R.symm h03))
  have a : ok 2 (f 2) = true := h2 2 (by simp) []
  have b : ok 0 (f 0) = true := h2 2 (by simp) [()]
  rw [e] at a; revert a b; cases f 0 <;> decide
/-- **With the last deed remembered, no record at all is needed** for the starts 2 and 3. -/
theorem no_record : ServesWithDeed step {2, 3} A ⊤ := by
  refine ⟨fun _ _ _ _ => trivial, fun _ => true, fun _ _ _ => false, fun _ _ _ => rfl, fun _ _ _ => rfl, fun s hs w => ?_⟩
  have key : ∀ (w : List Unit) s y, deed step (fun _ _ _ => false) w s y = if w.isEmpty then y else false := by
    intro w; induction w with
    | nil => exact fun _ _ => rfl
    | cons e w ih => intro s y; change deed step _ w _ false = _; rw [ih]; simp
  rw [key]; have := shared s hs w
  cases w <;> exact this
end Joint.Four
#print axioms Joint.Four.autonomous
#print axioms Joint.Four.autonomous'
#print axioms Joint.Four.shared_keeps
#print axioms Joint.Four.no_record
