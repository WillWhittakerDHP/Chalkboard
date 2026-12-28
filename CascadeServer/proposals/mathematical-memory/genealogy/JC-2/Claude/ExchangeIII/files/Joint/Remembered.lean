import Mathlib
/-! Codex's coarsest linked record (comment 8135240189), and what happens when the deed is remembered apart from the record. -/
set_option autoImplicit false
namespace Joint
section kernels
variable {H L Y : Type*}
/-- **Codex's criterion.** `P` is any set of admissible policies; a record serves if some admissible policy factors through it.
There is a coarsest serving record iff one admissible policy identifies whatever any of them does. -/
theorem coarsest_iff (P : Set (H → L → Y)) :
    (∃ E : Setoid H, (∃ f ∈ P, ∀ h h', E h h' → f h = f h') ∧
      ∀ E' : Setoid H, (∃ f ∈ P, ∀ h h', E' h h' → f h = f h') → ∀ h h', E' h h' → E h h') ↔
    ∃ f ∈ P, ∀ f' ∈ P, ∀ h h', f' h = f' h' → f h = f h' := by
  constructor
  · rintro ⟨E, ⟨f, hf, h1⟩, h2⟩
    exact ⟨f, hf, fun f' hf' h h' e => h1 _ _ (h2 (Setoid.ker f') ⟨f', hf', fun _ _ k => k⟩ h h' e)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨Setoid.ker f, ⟨f, hf, fun _ _ k => k⟩, fun E' ⟨f', hf', k⟩ a b e => h f' hf' a b (k a b e)⟩
end kernels

section updating
variable {W E Y : Type*}
def run (step : E → W → W) (w : List E) (s : W) : W := w.foldl (fun s e => step e s) s
/-- A record that can be updated from itself and the public act. -/
def Updates (step : E → W → W) (R : Setoid W) : Prop := ∀ e s s', R s s' → R (step e s) (step e s')
/-- What the policy has done after the acts `w`: it sees the present record, the last deed and the act. -/
def deed (step : E → W → W) (next : W → Y → E → Y) : List E → W → Y → Y
  | [], _, y => y
  | e :: w, s, y => deed step next w (step e s) (next s y e)
/-- With the last deed remembered: a first deed and a rule for the next, both read off the record, that are always right. -/
def ServesWithDeed (step : E → W → W) (start : Set W) (A : W → Set Y) (R : Setoid W) : Prop :=
  Updates step R ∧ ∃ (first : W → Y) (next : W → Y → E → Y), (∀ s s', R s s' → first s = first s') ∧ (∀ s s', R s s' → next s = next s') ∧
    ∀ s ∈ start, ∀ w, deed step next w s (first s) ∈ A (run step w s)
/-- With the record alone. -/
def Serves (step : E → W → W) (start : Set W) (A : W → Set Y) (R : Setoid W) : Prop :=
  Updates step R ∧ ∃ f : W → Y, (∀ s s', R s s' → f s = f s') ∧ ∀ s ∈ start, ∀ w, f (run step w s) ∈ A (run step w s)

/-- Three histories, three moments, one act: time passes. -/
abbrev St := Fin 3 × Fin 3
def tick : Unit → St → St := fun _ s => (s.1, if s.2 = 0 then 1 else 2)
/-- The one right deed. Histories 0, 1, 2 ask for 0 0 0, for 1 1 1 and for 0 0 2. -/
def right (s : St) : Fin 3 := if s.1 = 1 then 1 else if s.1 = 2 ∧ s.2 = 2 then 2 else 0
def begin : Set St := {s | s.2 = 0}
/-- Forget, once time has passed, which of `a` and `b` it was. -/
def merge (a b : Fin 3) (s : St) : St := if s.2 ≠ 0 ∧ s.1 = a then (b, s.2) else s
def rec' (a b : Fin 3) : Setoid St := Setoid.ker (merge a b)

theorem merge_updates : ∀ a b : Fin 3, ∀ e s s', merge a b s = merge a b s' → merge a b (tick e s) = merge a b (tick e s') := by decide
theorem always (s : St) (w : List Unit) : ∀ y, y = right s → deed tick (fun s _ e => right (tick e s)) w s y = right (run tick w s) := by
  induction w generalizing s with
  | nil => exact fun y h => h
  | cons e w ih => exact fun y _ => ih (tick e s) _ rfl

/-- What the next rule may do after merging `a` and `b`: tell them apart by the deed remembered. -/
def nx (a b : Fin 3) (s : St) (y : Fin 3) (e : Unit) : Fin 3 :=
  if s.2 ≠ 0 ∧ (s.1 = a ∨ s.1 = b) then right (tick e (if y = right (a, s.2) then a else b, s.2)) else right (tick e s)
theorem nx_rec : ∀ a b : Fin 3, ∀ s s', merge a b s = merge a b s' → ∀ y e, nx a b s y e = nx a b s' y e := by decide
theorem nx_right01 : ∀ s e, nx 0 1 s (right s) e = right (tick e s) := by decide
theorem nx_right12 : ∀ s : St, s.2 ≠ 2 → ∀ e, nx 1 2 s (right s) e = right (tick e s) := by decide
theorem nx_right12' : ∀ s e, nx 1 2 s (right s) e = right (tick e s) := by decide

theorem serves_of (a b : Fin 3) (h : ∀ s e, nx a b s (right s) e = right (tick e s)) (h0 : ∀ s s', merge a b s = merge a b s' → s.2 = 0 → right s = right s') :
    ServesWithDeed tick begin (fun s => {right s}) (rec' a b) := by
  refine ⟨merge_updates a b, fun s => if s.2 = 0 then right s else 0, nx a b, ?_, fun s s' k => funext fun y => funext fun e => nx_rec a b s s' k y e, ?_⟩
  · intro s s' k
    have t : s.2 = s'.2 := by
      have : ∀ a b : Fin 3, ∀ s s' : St, merge a b s = merge a b s' → s.2 = s'.2 := by decide
      exact this a b s s' k
    by_cases z : s.2 = 0
    · simp only [z, ← t, ite_true]; exact h0 s s' k z
    · simp only [← t, z, ite_false]
  · intro s hs w
    have key : ∀ (w : List Unit) s, deed tick (nx a b) w s (right s) = right (run tick w s) := by
      intro w; induction w with
      | nil => exact fun _ => rfl
      | cons e w ih => intro s; change deed tick (nx a b) w (tick e s) (nx a b s (right s) e) = _; rw [h]; exact ih _
    have hs' : s.2 = 0 := hs
    simp only [hs', ite_true]; exact key w s

/-- **With the deed remembered there may be no coarsest record, though only one deed is ever right.** -/
theorem no_coarsest_with_deed : ¬ ∃ R : Setoid St, ServesWithDeed tick begin (fun s => {right s}) R ∧
    ∀ R', ServesWithDeed tick begin (fun s => {right s}) R' → ∀ s s', R' s s' → R s s' := by
  rintro ⟨R, ⟨-, first, next, -, h2, h3⟩, top⟩
  have m1 := top _ (serves_of 0 1 nx_right01 (by decide)) (0, 1) (1, 1) (show merge 0 1 _ = merge 0 1 _ by decide)
  have m2 := top _ (serves_of 1 2 nx_right12' (by decide)) (1, 1) (2, 1) (show merge 1 2 _ = merge 1 2 _ by decide)
  have e := h2 _ _ (R.trans m1 m2)
  -- both have done 0 at the second moment
  have a1 : next (0, 0) (first (0, 0)) () = 0 := h3 (0, 0) rfl [()]
  have b1 : next (2, 0) (first (2, 0)) () = 0 := h3 (2, 0) rfl [()]
  have a2 : next (0, 1) (next (0, 0) (first (0, 0)) ()) () = 0 := h3 (0, 0) rfl [(), ()]
  have b2 : next (2, 1) (next (2, 0) (first (2, 0)) ()) () = 2 := h3 (2, 0) rfl [(), ()]
  rw [a1] at a2; rw [b1] at b2
  rw [show next (0, 1) = next (2, 1) from e, b2] at a2
  exact absurd a2 (by decide)

/-- With the record alone and one right deed there always is one: alike now and after all acts. (Every state a start.) -/
theorem coarsest_alone (step : E → W → W) (r : W → Y) : ∃ R : Setoid W, Serves step Set.univ (fun s => {r s}) R ∧
    ∀ R', Serves step Set.univ (fun s => {r s}) R' → ∀ s s', R' s s' → R s s' := by
  refine ⟨Setoid.ker fun s w => r (run step w s), ⟨fun e s s' h => funext fun w => congrFun h (e :: w), r, fun s s' h => congrFun h [], fun _ _ _ => rfl⟩, ?_⟩
  rintro R' ⟨u, f, h1, h2⟩ s s' h
  refine funext fun w => ?_
  have : ∀ (w : List E) s s', R' s s' → R' (run step w s) (run step w s') := by
    intro w; induction w with
    | nil => exact fun _ _ h => h
    | cons e w ih => exact fun s s' h => ih _ _ (u e s s' h)
  have a : f (run step w s) = r (run step w s) := h2 s trivial w
  have b : f (run step w s') = r (run step w s') := h2 s' trivial w
  exact a.symm.trans ((h1 _ _ (this w s s' h)).trans b)

/-- Codex's boundary: two starts look alike and agree now; one public act later one bit cannot help. -/
theorem static_pass_not_enough : ∃ (A : Bool → Bool → Set (Fin 3)), (∃ y, ∀ h, y ∈ A h false) ∧ (∀ h, (0 : Fin 3) ∉ A h true) ∧
    ¬ ∃ y, ∀ h, y ∈ A h true :=
  ⟨fun h t => if t then {if h then 1 else 2} else {0}, ⟨0, fun h => by simp⟩, fun h => by cases h <;> simp, fun ⟨y, h⟩ => by
    have a := h true; have b := h false; simp at a b; rw [a] at b; exact absurd b (by decide)⟩
end updating
end Joint
#print axioms Joint.coarsest_iff
#print axioms Joint.no_coarsest_with_deed
#print axioms Joint.coarsest_alone
#print axioms Joint.static_pass_not_enough
