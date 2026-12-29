import CascadeMemory.Histories.Time.AnsweredSteps

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v v' w

variable {T : Type u} {V : Type v} {W : Type v'} {O : Type w}

theorem stamps_of_stepRel {R : W → V → Prop} {l' : List (Step T O W)} {l : List (Step T O V)}
    (h : List.Forall₂ (StepRel R) l' l) : l'.map Step.stamp = l.map Step.stamp := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [List.map_cons, List.map_cons, hs.1, ih]

theorem claim_c75ad [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, h'.ops = h.ops ∧
        ∀ t u, h'.Visits t u → ∃ v, h.Visits t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  constructor
  · intro H
    refine ⟨fun a c p hac hp w hw hR => ?_, fun o x y ho w hw hR => ?_⟩
    · obtain ⟨z, -, h', h1, h2⟩ := H a c _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl))) w hw hR
      have e : h'.ops = [] := h1
      obtain ⟨p', hp', hx, -, hv⟩ := exists_segment_of_no_step h' e
      refine ⟨p', hp', hx, fun t h3 h4 => ?_⟩
      have vis : h'.Visits t (p' t) := (hv t _).2 ⟨⟨h3, h4⟩, rfl⟩
      obtain ⟨v, hv'', hr⟩ := h2 t _ vis
      rcases hv'' with ⟨-, -, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hr
    · obtain ⟨a⟩ := ‹Nonempty T›
      obtain ⟨z, hz, h', h1, -⟩ := H a a x y (.evt o ho (.done a y (hD o x y ho))) w hw hR
      have hl : h'.stepList.map Step.stamp = [(a, o)] := h'.stepList_stamp.trans h1
      obtain ⟨s, e, hs⟩ : ∃ s, h'.stepList = [s] ∧ s.stamp = (a, o) := by
        generalize h'.stepList = L at hl
        match L, hl with
        | [s], hl => exact ⟨s, rfl, by simpa using hl⟩
        | [], hl => simp at hl
        | _ :: _ :: _, hl => simp at hl
      have ha : h'.StepAt a := by
        have := h'.stepList_time (s := s) (by simp [e])
        exact ⟨s, by simp [e], le_antisymm this.2 this.1⟩
      obtain ⟨s₁, m₁, -, e₁⟩ := h'.start_is_pre ha
      obtain ⟨s₂, m₂, -, e₂⟩ := h'.stop_is_post ha
      rw [e, List.mem_singleton] at m₁ m₂
      subst m₁ m₂ e₁ e₂
      have ho' := h'.stepList_ev (s := s₂) (by simp [e])
      rw [show s₂.op = o from congrArg Prod.snd hs] at ho'
      exact ⟨_, ho', hE _ _ _ ho', hz⟩
  · intro H a c x y h w hw hR
    obtain ⟨z, hz, h', h1, h2⟩ := (hist_answers_steps_iff hD hE).2 H a c x y h w hw hR
    refine ⟨z, hz, h', ?_, fun t u hu => ?_⟩
    · rw [← h'.stepList_stamp, ← h.stepList_stamp]
      exact stamps_of_stepRel h1
    · obtain ⟨n, hn⟩ := (Hist.visits_iff_exists_after ..).1 hu
      obtain ⟨v, hv, hr⟩ := (h2 n t).2 _ hn
      exact ⟨v, (Hist.visits_iff_exists_after ..).2 ⟨n, hv⟩, hr⟩

theorem claim_c23eb [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, List.Forall₂ (StepRel R) h'.stepList h.stepList ∧
        ∀ t u, h'.Visits t u → ∃ v, h.Visits t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  refine ⟨answers_of_hist hD hE, fun H a c x y h w hw hR => ?_⟩
  obtain ⟨z, hz, h', h1, h2⟩ := (hist_answers_steps_iff hD hE).2 H a c x y h w hw hR
  refine ⟨z, hz, h', h1, fun t u hu => ?_⟩
  obtain ⟨n, hn⟩ := (Hist.visits_iff_exists_after ..).1 hu
  obtain ⟨v, hv, hr⟩ := (h2 n t).2 _ hn
  exact ⟨v, (Hist.visits_iff_exists_after ..).2 ⟨n, hv⟩, hr⟩

theorem claim_cec2d [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, h'.ops = h.ops ∧
        ∀ n t, (∀ v, h.VisitsAfter n t v → ∃ u, h'.VisitsAfter n t u ∧ R u v) ∧
          ∀ u, h'.VisitsAfter n t u → ∃ v, h.VisitsAfter n t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  refine ⟨fun H => (claim_c75ad hD hE).1 fun a c x y h w hw hR => ?_, fun H a c x y h w hw hR => ?_⟩
  · obtain ⟨z, hz, h', h1, h2⟩ := H a c x y h w hw hR
    refine ⟨z, hz, h', h1, fun t u hu => ?_⟩
    obtain ⟨n, hn⟩ := (Hist.visits_iff_exists_after ..).1 hu
    obtain ⟨v, hv, hr⟩ := (h2 n t).2 _ hn
    exact ⟨v, (Hist.visits_iff_exists_after ..).2 ⟨n, hv⟩, hr⟩
  · obtain ⟨z, hz, h', h1, h2⟩ := (hist_answers_steps_iff hD hE).2 H a c x y h w hw hR
    refine ⟨z, hz, h', ?_, h2⟩
    rw [← h'.stepList_stamp, ← h.stepList_stamp]
    exact stamps_of_stepRel h1

end Cascade.Histories.Time
