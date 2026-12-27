import Main
import CascadeMemory.Inquiry.Issues.MentionSome
/-! Bridge (lead, informed): the questions of Cascade are exactly what order-sensitive acts leave open. -/
set_option autoImplicit false
namespace Y0
open _root_.Inquiry.Resolution
variable {W : Type}
/-- An act that never gives up a commitment is settled exactly on an issue, and every issue arises so. No finiteness. -/
theorem isIssue_iff_act (I : Issue W) : IsIssue I ↔ ∃ f : Set W → Set W, (∀ c, f c ≤ c) ∧ ∀ c, c ∈ I ↔ N3.Quiet f c := by
  classical
  constructor
  · intro h
    refine ⟨fun c => if c ∈ I then c else ∅, fun c => ?_, fun c => ⟨fun hc y hy => ?_, fun hq => ?_⟩⟩
    · dsimp only; split
      exacts [le_rfl, Set.empty_subset _]
    · have hy' := h.down c y hy hc
      simp [hc, hy', Set.inter_eq_right.2 hy]
    · by_contra hc
      obtain ⟨w, hw⟩ : c.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hc (e ▸ h.empty_mem)
      have := hq {w} (Set.singleton_subset_iff.2 hw)
      simp [hc, h.cover w] at this
  · rintro ⟨f, hf, h⟩
    refine ⟨(h _).2 (N3.quiet_bot f hf), fun s t hts hs => (h _).2 (N3.quiet_down ((h _).1 hs) hts), fun w => (h _).2 (N3.quiet_atom hf ?_)⟩
    exact Set.isAtom_singleton w
/-- Acceptable answers, derived: every relation that accepts something everywhere is, up to what settles it, one read off an act. -/
theorem answers_from_act (f : Set W → Set W) (hf : ∀ c, f c ≤ c) :
    {c | N3.Quiet f c} = mentionSome (fun (w : W) (a : {c // N3.Quiet f c}) => w ∈ a.1) := by
  have := Cascade.Inquiry.Issues.MentionSome.eq_mentionSome_mem {c | N3.Quiet f c} fun s t hts hs => N3.quiet_down hs hts
  exact this
theorem act_from_answers {A : Type} (R : W → A → Prop) (hA : Nonempty A) (hR : ∀ w, ∃ a, R w a) :
    ∃ f : Set W → Set W, (∀ c, f c ≤ c) ∧ ∀ c, c ∈ mentionSome R ↔ N3.Quiet f c :=
  (isIssue_iff_act _).1 ((Cascade.Inquiry.Issues.MentionSome.isIssue_mentionSome_iff R).2 ⟨hA, hR⟩)
/-- What the act forgets: which answers were on offer. Two relations, one act. -/
theorem names_lost : ∃ (R : Unit → Bool → Prop) (R' : Unit → Bool → Prop), R ≠ R' ∧ mentionSome R = mentionSome R' :=
  ⟨fun _ _ => True, fun _ b => b = true, fun h => by simpa using congrFun (congrFun h ()) false,
    Set.ext fun s => ⟨fun _ => ⟨true, fun _ _ => rfl⟩, fun _ => ⟨true, fun _ _ => trivial⟩⟩⟩
end Y0
#print axioms Y0.isIssue_iff_act
#print axioms Y0.answers_from_act
#print axioms Y0.act_from_answers
#print axioms Y0.names_lost
