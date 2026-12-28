import Remembered
/-! Codex's criterion (comment 8135329195): with one right deed at each state and the last deed remembered, a coarsest record exists
iff "can be merged" is transitive. -/
set_option autoImplicit false
namespace Joint
variable {W E Y : Type*} (step : E → W → W) (start : Set W) (d : W → Y)
def Reached (s : W) : Prop := ∃ t ∈ start, ∃ w, run step w t = s
/-- Pairs no record may merge. -/
def Forbidden (s s' : W) : Prop := (s ∈ start ∧ s' ∈ start ∧ d s ≠ d s') ∨
  (Reached step start s ∧ Reached step start s' ∧ d s = d s' ∧ ∃ e, d (step e s) ≠ d (step e s'))
abbrev Good (R : Setoid W) : Prop := ServesWithDeed step start (fun s => {d s}) R
theorem run_snoc (w : List E) (e : E) (s : W) : run step (w ++ [e]) s = step e (run step w s) := by simp [run]

theorem deed_right {first : W → Y} {next : W → Y → E → Y} (h : ∀ s ∈ start, ∀ w, deed step next w s (first s) ∈ ({d (run step w s)} : Set Y))
    {s : W} (hs : s ∈ start) (w : List E) (e : E) : next (run step w s) (d (run step w s)) e = d (step e (run step w s)) := by
  have snoc : ∀ (w : List E) (s : W) (y : Y), deed step next (w ++ [e]) s y = next (run step w s) (deed step next w s y) e := by
    intro w; induction w with
    | nil => exact fun _ _ => rfl
    | cons a w ih => exact fun s y => ih _ _
  have a : deed step next w s (first s) = _ := h s hs w
  have b : deed step next (w ++ [e]) s (first s) = _ := h s hs (w ++ [e])
  rw [snoc, a, run_snoc] at b; exact b

theorem good_iff (R : Setoid W) : Good step start d R ↔ Updates step R ∧ ∀ s s', R s s' → ¬ Forbidden step start d s s' := by
  classical
  constructor
  · rintro ⟨u, first, next, h1, h2, h3⟩
    refine ⟨u, fun s s' r => ?_⟩
    rintro (⟨a, b, c⟩ | ⟨⟨t, ht, w, rfl⟩, ⟨t', ht', w', rfl⟩, c, e, k⟩)
    · exact c ((h3 s a []).symm.trans ((h1 _ _ r).trans (h3 s' b [])))
    · refine k ?_
      rw [← deed_right step start d h3 ht w e, ← deed_right step start d h3 ht' w' e, h2 _ _ r, c]
  · rintro ⟨u, h⟩
    let q : W → Quotient R := Quotient.mk R
    have hq : ∀ s s', R s s' → q s = q s' := fun _ _ r => Quotient.sound r
    have hq' : ∀ s s', q s = q s' → R s s' := fun _ _ r => Quotient.exact r
    let F : Quotient R → Y := fun c => if k : ∃ t ∈ start, q t = c then d k.choose else d c.out
    let N : Quotient R → Y → E → Y := fun c y e => if k : ∃ t, Reached step start t ∧ q t = c ∧ d t = y then d (step e k.choose) else y
    have hF : ∀ s ∈ start, F (q s) = d s := fun s hs => by
      have k : ∃ t ∈ start, q t = q s := ⟨s, hs, rfl⟩
      simp only [F, dite_eq_left k]
      by_contra ne
      exact h _ _ (hq' _ _ k.choose_spec.2) (.inl ⟨k.choose_spec.1, hs, ne⟩)
    have hN : ∀ s, Reached step start s → ∀ e, N (q s) (d s) e = d (step e s) := fun s hs e => by
      have k : ∃ t, Reached step start t ∧ q t = q s ∧ d t = d s := ⟨s, hs, rfl, rfl⟩
      simp only [N, dite_eq_left k]
      by_contra ne
      exact h _ _ (hq' _ _ k.choose_spec.2.1) (.inr ⟨k.choose_spec.1, hs, k.choose_spec.2.2, e, ne⟩)
    refine ⟨u, fun s => F (q s), fun s => N (q s), fun s s' r => congrArg F (hq s s' r), fun s s' r => congrArg N (hq s s' r), fun s hs w => ?_⟩
    have key : ∀ (w : List E) s, Reached step start s → deed step (fun s => N (q s)) w s (d s) = d (run step w s) := by
      intro w; induction w with
      | nil => exact fun _ _ => rfl
      | cons e w ih =>
        intro s hs
        change deed step (fun s => N (q s)) w (step e s) (N (q s) (d s) e) = _
        rw [hN s hs e]
        obtain ⟨t, ht, v, rfl⟩ := hs
        exact ih _ ⟨t, ht, v ++ [e], run_snoc step v e t⟩
    change deed step (fun s => N (q s)) w s (F (q s)) = _
    rw [hF s hs]; exact key w s ⟨s, hs, [], rfl⟩

/-- Some serving record merges the two. -/
def Allowed (s s' : W) : Prop := ∃ R : Setoid W, Good step start d R ∧ R s s'
/-- **Codex's criterion.** -/
theorem coarsest_iff_transitive : (∃ R : Setoid W, Good step start d R ∧ ∀ R', Good step start d R' → ∀ s s', R' s s' → R s s') ↔
    ∀ a b c, Allowed step start d a b → Allowed step start d b c → Allowed step start d a c := by
  constructor
  · rintro ⟨R, h, top⟩ a b c ⟨R1, h1, r1⟩ ⟨R2, h2, r2⟩
    exact ⟨R, h, R.trans (top R1 h1 _ _ r1) (top R2 h2 _ _ r2)⟩
  · intro tr
    have bot : Good step start d ⊥ := (good_iff step start d _).2 ⟨fun e s s' h => by
      have : s = s' := h
      subst this; rfl, fun s s' h => by
      have : s = s' := h
      subst this; rintro (⟨-, -, k⟩ | ⟨-, -, -, e, k⟩) <;> exact k rfl⟩
    refine ⟨⟨Allowed step start d, fun s => ⟨⊥, bot, rfl⟩, fun ⟨R, h, r⟩ => ⟨R, h, R.symm r⟩, fun h k => tr _ _ _ h k⟩, ?_, fun R' h s s' r => ⟨R', h, r⟩⟩
    refine (good_iff step start d _).2 ⟨fun e s s' ⟨R, h, r⟩ => ⟨R, h, h.1 e s s' r⟩, fun s s' ⟨R, h, r⟩ => ((good_iff step start d R).1 h).2 s s' r⟩
end Joint
#print axioms Joint.good_iff
#print axioms Joint.coarsest_iff_transitive
