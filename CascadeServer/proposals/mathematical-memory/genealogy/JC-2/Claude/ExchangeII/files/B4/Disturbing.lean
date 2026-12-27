import Shared
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions

/-!
# Tests that change their subject

Definitions are the present ones.  `perform_congr` compares two performances; `exists_lasting_list` is
`exists_list_forall` for pairs of states.
-/

set_option autoImplicit false
namespace B4
open Cascade.Inquiry.DisturbingTests.AdaptivePlans Inquiry.Resolution

variable {X X' E Y A : Type} {M : Model X E Y} {M' : Model X' E Y} {F : Set X} {f : X → A}

/-- **Comparison** (from the earlier plan).  A relation that makes the next readings agree and passes to the next
position gives the same readings and tests, and holds at the end. -/
theorem perform_congr {ρ : Tree E Y → X → X' → Prop} (step : ∀ e k x x', ρ (.ask e k) x x' →
      M.read e x = M'.read e x' ∧ ρ (k (M.read e x)) (M.effect e x) (M'.effect e x')) :
    ∀ {t : Tree E Y} {x : X} {x' : X'}, ρ t x x' → M.run t x = M'.run t x' ∧ M.asks t x = M'.asks t x' ∧
      ρ (.done ()) (M.final (M.asks t x) x) (M'.final (M'.asks t x') x')
  | .done (), _, _, h => ⟨rfl, rfl, h⟩
  | .ask e k, x, x', h => by
    obtain ⟨hr, hρ⟩ := step e k x x' h
    obtain ⟨h1, h2, h3⟩ := perform_congr step hρ
    rw [hr] at h1 h2 h3
    exact ⟨by simp only [Model.run, hr, h1], by simp only [Model.asks, hr, h2], by simp only [Model.asks, hr]; exact h3⟩

theorem asks_list (w : List E) (x : X) : M.asks (preset w) x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg (e :: ·) (ih _)

/-- What a list reads last. -/
theorem read_last {w : List E} {e : E} {x y : X} (h : M.run (preset (w ++ [e])) x = M.run (preset (w ++ [e])) y) :
    M.read e (M.final w x) = M.read e (M.final w y) := by
  induction w generalizing x y with
  | nil => exact (List.cons.inj h).1
  | cons a w ih => exact ih (List.cons.inj h).2

/-- Two states that read alike on the list of tests performed on one of them read alike under the strategy. -/
theorem run_eq_of_list {t : Tree E Y} {x x' : X} (h : M.run (preset (M.asks t x)) x = M.run (preset (M.asks t x)) x') :
    M.run t x = M.run t x' ∧ M.asks t x = M.asks t x' :=
  have := perform_congr (M := M) (M' := M)
    (ρ := fun t x x' => M.run (preset (M.asks t x)) x = M.run (preset (M.asks t x)) x')
    (fun _ _ _ _ h => List.cons.inj h) h
  ⟨this.1, this.2.1⟩

theorem mem_lasting_iff [Nonempty A] {S : Set X} : S ∈ lasting M.effect (partIssue f) ↔
    ∀ x ∈ S, ∀ y ∈ S, ∀ u, f (after M.effect u x) = f (after M.effect u y) := by
  have key (u : List E) : after M.effect u '' S ∈ partIssue f ↔
      ∀ x ∈ S, ∀ y ∈ S, f (after M.effect u x) = f (after M.effect u y) := by
    change (∃ a, ∀ z ∈ after M.effect u '' S, f z = a) ↔ _
    simp only [Set.forall_mem_image]
    exact const_iff (f := fun x => f (after M.effect u x))
  exact (forall_congr' key).trans
    ⟨fun h x hx y hy u => h u x hx y hy, fun h u x hx y hy => h x hx y hy u⟩

theorem settles_lasting_iff {t : Tree E Y} : M.SettlesPresent F (lasting M.effect (partIssue f)) t ↔
    ∀ x ∈ F, ∀ y ∈ F, M.run t x = M.run t y → ∀ u,
      f (after M.effect u (M.final (M.asks t x) x)) = f (after M.effect u (M.final (M.asks t y) y)) := by
  constructor
  · intro h x hx y hy hr
    have : Nonempty A := ⟨f x⟩
    exact mem_lasting_iff.1 (h y hy) _ ⟨x, ⟨hx, hr⟩, rfl⟩ _ ⟨y, ⟨hy, rfl⟩, rfl⟩
  · intro h x hx
    have : Nonempty A := ⟨f x⟩
    refine mem_lasting_iff.2 ?_
    rintro _ ⟨y, ⟨hy, hr⟩, rfl⟩ _ ⟨z, ⟨hz, hr'⟩, rfl⟩
    exact h y hy z hz (hr.trans hr'.symm)

theorem list_settles_lasting_iff {w : List E} : M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) ↔
    ∀ x ∈ F, ∀ y ∈ F, M.run (preset w) x = M.run (preset w) y → ∀ u,
      f (after M.effect u (M.final w x)) = f (after M.effect u (M.final w y)) := by
  simp only [settles_lasting_iff, asks_list]

open Classical in
/-- What a test does to two states: `none` once the readings have told them apart. -/
noncomputable def both (M : Model X E Y) (e : E) : Option (X × X) → Option (X × X)
  | none => none
  | some p => if M.read e p.1 = M.read e p.2 then some (M.effect e p.1, M.effect e p.2) else none

theorem act_both (w : List E) (p : X × X) : (act (both M) w (some p) = none ∧
      M.run (preset w) p.1 ≠ M.run (preset w) p.2) ∨
    (act (both M) w (some p) = some (M.final w p.1, M.final w p.2) ∧ M.run (preset w) p.1 = M.run (preset w) p.2) := by
  have hn (w : List E) : act (both M) w none = none := by
    induction w with
    | nil => rfl
    | cons e w ih => exact ih
  induction w generalizing p with
  | nil => exact .inr ⟨rfl, rfl⟩
  | cons e w ih =>
    by_cases h : M.read e p.1 = M.read e p.2
    · have hb : act (both M) (e :: w) (some p) = act (both M) w (some (M.effect e p.1, M.effect e p.2)) := by
        simp only [act, List.foldl_cons, both, h, ite_true]
      rw [hb]
      exact (ih _).imp (fun h' => ⟨h'.1, fun hc => h'.2 (List.cons.inj hc).2⟩)
        fun h' => ⟨h'.1, congrArg₂ List.cons h h'.2⟩
    · have hb : act (both M) (e :: w) (some p) = act (both M) w none := by
        simp only [act, List.foldl_cons, both, h, ite_false]
      exact .inl ⟨hb.trans (hn w), fun hc => h (List.cons.inj hc).1⟩

/-- **A fixed list from pairs**, with the square of the number of unordered pairs of different states. -/
theorem exists_lasting_list (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) y →
      ∀ u, f (after M.effect u (M.final v x)) = f (after M.effect u (M.final v y))) :
    ∃ w : List E, w.length ≤ F.ncard.choose 2 * F.ncard.choose 2 ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  let C : Set (Option (X × X)) := {o | ∀ p ∈ o, p.1 ∈ F ∧ p.2 ∈ F}
  let good : Set (Option (X × X)) := {o | ∀ p ∈ o, ∀ u, f (after M.effect u p.1) = f (after M.effect u p.2)}
  let φ : Option (X × X) → Option (Sym2 X) := Option.map fun p => s(p.1, p.2)
  have good_iff (w : List E) (p : X × X) : act (both M) w (some p) ∈ good ↔
      (M.run (preset w) p.1 = M.run (preset w) p.2 →
        ∀ u, f (after M.effect u (M.final w p.1)) = f (after M.effect u (M.final w p.2))) := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := act_both (M := M) w p <;> simp [good, h1, h2]
  have hC : ∀ e, ∀ s ∈ C, both M e s ∈ C := by
    rintro e (_ | p) hs q hq
    · simp [both] at hq
    · simp only [both] at hq
      split_ifs at hq
      · obtain rfl := Option.mem_some_iff.1 hq
        exact ⟨hcl e _ (hs p rfl).1, hcl e _ (hs p rfl).2⟩
      · simp at hq
  have hg : ∀ e, ∀ s ∈ good, both M e s ∈ good := by
    rintro e (_ | p) hs q hq
    · simp [both] at hq
    · simp only [both] at hq
      split_ifs at hq
      · obtain rfl := Option.mem_some_iff.1 hq
        exact fun u => hs p rfl (e :: u)
      · simp at hq
  have hφ : ∀ s s', φ s = φ s' → ∀ w, act (both M) w s ∈ good → act (both M) w s' ∈ good := by
    rintro (_ | p) (_ | q) hpq w hw
    · exact hw
    · simp [φ] at hpq
    · simp [φ] at hpq
    · rw [good_iff] at hw ⊢
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 (Option.some.inj hpq)
      · rwa [← h1, ← h2]
      · rw [← h1, ← h2]; exact fun hr u => (hw hr.symm u).symm
  let B : Set (Sym2 X) := {z | ¬ z.IsDiag ∧ ∀ x ∈ z, x ∈ F}
  obtain ⟨hBf, hBc⟩ := ncard_unordered_le hF (B := B) fun _ h => h
  have hsub : φ '' (C \ good) ⊆ some '' B := by
    rintro _ ⟨_ | p, ⟨hp, hn⟩, rfl⟩
    · exact (hn (by simp [good])).elim
    · refine ⟨s(p.1, p.2), ⟨fun hd => hn ?_, fun x hx => ?_⟩, rfl⟩
      · rintro _ ⟨⟩ u; rw [show p.1 = p.2 from hd]
      · obtain rfl | rfl := Sym2.mem_iff.1 hx
        exacts [(hp p rfl).1, (hp p rfl).2]
  have hfin := (hBf.image some).subset hsub
  have hcard := ((Set.ncard_le_ncard hsub (hBf.image _)).trans (Set.ncard_image_le hBf)).trans hBc
  obtain ⟨w, hl, hw⟩ := exists_list_forall hC hg hφ hfin (by
    rintro (_ | p) hp
    · exact ⟨[], by simp [good]⟩
    · exact (h _ (hp p rfl).1 _ (hp p rfl).2).imp fun v hv => (good_iff v p).2 hv)
  refine ⟨w, hl.trans (Nat.mul_le_mul hcard hcard), list_settles_lasting_iff.2 fun x hx y hy hr => ?_⟩
  exact (good_iff w (x, y)).1 (hw _ (by rintro _ ⟨⟩; exact ⟨hx, hy⟩)) hr

/-- What a strategy settles lastingly, some list settles for each two states: no finiteness, no closure. -/
theorem pairs_of_strategy {t : Tree E Y} (h : M.SettlesPresent F (lasting M.effect (partIssue f)) t) :
    ∀ x ∈ F, ∀ y ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) y →
      ∀ u, f (after M.effect u (M.final v x)) = f (after M.effect u (M.final v y)) := fun x hx y hy =>
  ⟨M.asks t x, fun hr => by
    obtain ⟨h1, h2⟩ := run_eq_of_list hr
    simpa only [← h2] using settles_lasting_iff.1 h x hx y hy h1⟩

end B4
#print axioms B4.exists_lasting_list
#print axioms B4.pairs_of_strategy
