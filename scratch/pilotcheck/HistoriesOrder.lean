import CascadeMemory.Histories.Time.AnsweredSteps

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v v' w

variable {T : Type u} {V : Type v} {W : Type v'} {O : Type w}

theorem segment_of_no_step_partial [PartialOrder T] {E : SegmentLaw T W} {Ev' : O → W → W → Prop} {a c : T}
    {w z : W} (h' : Hist E Ev' a c w z) (e : h'.ops = []) :
    ∃ p', E.L.Adm a c p' ∧ p' a = w ∧ ∀ t u, h'.Visits t u → u = p' t := by
  induction h' with
  | done a x hx => exact ⟨_, E.unit a x hx, rfl, fun t u hu => hu.2⟩
  | @seg a b c x y p hab hp hx r ih =>
    obtain ⟨q, hq, hqb, hv⟩ := ih e
    classical
    have right {t} (ht : b ≤ t) : (Set.Iic b).piecewise p q t = q t := by
      rcases ht.eq_or_lt with rfl | ht
      · exact (Set.piecewise_eq_of_mem _ _ _ le_rfl).trans hqb.symm
      · exact Set.piecewise_eq_of_notMem _ _ _ ht.not_ge
    have left {t} (ht : t ≤ b) : (Set.Iic b).piecewise p q t = p t := Set.piecewise_eq_of_mem _ _ _ ht
    refine ⟨(Set.Iic b).piecewise p q, ?_, (left hab).trans hx, fun t u hu => ?_⟩
    · exact E.L.glue hab r.le (E.L.ext (fun t _ h2 => (left h2).symm) hp)
        (E.L.ext (fun t h1 _ => (right h1).symm) hq)
    · rcases hu with ⟨-, h2, rfl⟩ | hu
      · exact (left h2).symm
      · exact (hv t u hu).trans (right (r.visits_time hu).1).symm
  | evt => simp [Hist.ops] at e

theorem claim_c54f1 [PartialOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, List.Forall₂ (StepRel R) h'.stepList h.stepList ∧
        ∀ n t, (∀ v, h.VisitsAfter n t v → ∃ u, h'.VisitsAfter n t u ∧ R u v) ∧
          ∀ u, h'.VisitsAfter n t u → ∃ v, h.VisitsAfter n t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  constructor
  · intro H
    refine ⟨fun a c p hac hp w hw hR => ?_, fun o x y ho w hw hR => ?_⟩
    · obtain ⟨z, -, h', h1, h2⟩ := H a c _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl))) w hw hR
      have e : h'.ops = [] := by
        rw [← h'.stepList_stamp, List.map_eq_nil_iff]
        exact List.forall₂_nil_right_iff.1 h1
      obtain ⟨p', hp', hx, hv⟩ := segment_of_no_step_partial h' e
      refine ⟨p', hp', hx, fun t h3 h4 => ?_⟩
      obtain ⟨u, hu, hr⟩ := (h2 0 t).1 (p t) (Or.inl ⟨rfl, ⟨h3, h4⟩, rfl⟩)
      have hup := hv t u ((Hist.visits_iff_exists_after h').2 ⟨0, hu⟩)
      subst hup
      exact hr
    · obtain ⟨a⟩ := ‹Nonempty T›
      obtain ⟨z, hz, h', h1, -⟩ := H a a x y (.evt o ho (.done a y (hD o x y ho))) w hw hR
      obtain ⟨s, l, hs, hl, e⟩ := List.forall₂_cons_right_iff.1 h1
      obtain rfl := List.forall₂_nil_right_iff.1 hl
      have ha : h'.StepAt a := by
        have := h'.stepList_time (s := s) (by simp [e])
        exact ⟨s, by simp [e], le_antisymm this.2 this.1⟩
      obtain ⟨s₁, m₁, -, e₁⟩ := h'.start_is_pre ha
      obtain ⟨s₂, m₂, -, e₂⟩ := h'.stop_is_post ha
      rw [e, List.mem_singleton] at m₁ m₂
      subst m₁ m₂ e₁ e₂
      have ho' := h'.stepList_ev (s := s₂) (by simp [e])
      rw [show s₂.op = o from congrArg Prod.snd hs.1] at ho'
      exact ⟨_, ho', hE _ _ _ ho', hs.2.2⟩
  · rintro ⟨h₁, h₂⟩ a c x y h w hw hR
    exact Hist.exists_related (fun _ h => h) (fun _ _ h _ _ => h) h₁ h (fun e _ => h₂ e.2) hw hR

end Cascade.Histories.Time
