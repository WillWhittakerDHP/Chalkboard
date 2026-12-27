import B2New
import B2Origin
import Solve
set_option autoImplicit false
namespace V2
open Rival V
/-! ## 12 -/
section
variable {X E O Y : Type} [DecidableEq O] {R : X → Y → Bool} {Ys : List Y} {t : E → X → O} {A : List E}
theorem can_restrict {D : Set (Set X)} {J : Set E} {n : ℕ} {Γ Δ : Set X} (h : Δ ⊆ Γ) :
    Can t (always J) stay D () n Γ → Can t (always J) stay D () n Δ := fun ⟨p, a, s⟩ => ⟨p, a, fun K hK => s K (hK.trans h)⟩
theorem solve_sound [Nonempty Y] (hY : ∀ y, y ∈ Ys) : ∀ (n : ℕ) (Γ : List X),
    (solve R Ys t A n Γ = .yes → Can t (always {e | e ∈ A}) stay (answers fun x y => R x y = true) () n {x | x ∈ Γ}) ∧
    (solve R Ys t A n Γ = .no → ∀ m, ¬ Can t (always {e | e ∈ A}) stay (answers fun x y => R x y = true) () m {x | x ∈ Γ}) := by
  have h0 : ∅ ∉ answers fun (x : X) (y : Y) => R x y = true := fun h => h ⟨Classical.arbitrary Y, by simp⟩
  have cel (Γ : List X) (e : E) (o : O) : cell t {x | x ∈ Γ} e o = {x | x ∈ Γ.filter fun x => t e x = o} := by
    ext x; simp [cell]
  have yes (n : ℕ) (Γ : List X) (h : ok R Ys Γ = true) :
      Can t (always {e | e ∈ A}) stay (answers fun x y => R x y = true) () n {x | x ∈ Γ} :=
    can_mono (Nat.zero_le _) (can_zero.2 ((met_iff (answers_upper _)).2 fun k => k ((ok_iff hY).1 h)))
  have no (Γ : List X) (h : ¬ ok R Ys Γ = true) (hf : A.find? (sep t Γ) = none) (m : ℕ) :
      ¬ Can t (always {e | e ∈ A}) stay (answers fun x y => R x y = true) () m {x | x ∈ Γ} := by
    rintro ⟨p, a, s⟩
    have d : {x | x ∈ Γ} ∈ answers fun x y => R x y = true := fun k => h ((ok_iff hY).2 k)
    refine not_blind_of_breaks (Set.nonempty_iff_ne_empty.2 fun k => h0 (k ▸ d)) a (s _ le_rfl d) fun e he hs => ?_
    exact List.find?_eq_none.1 hf e he (sep_iff.2 hs)
  intro n
  induction n with
  | zero =>
    intro Γ; rw [solve_eq]; split_ifs with h
    · exact ⟨fun _ => yes 0 Γ h, by simp⟩
    · cases hf : A.find? (sep t Γ) with
      | none => exact ⟨by simp, fun _ => no Γ h hf⟩
      | some e => simp
  | succ n ih =>
    intro Γ; rw [solve_eq]; split_ifs with h
    · exact ⟨fun _ => yes _ Γ h, by simp⟩
    · cases hf : A.find? (sep t Γ) with
      | none => exact ⟨by simp, fun _ => no Γ h hf⟩
      | some e =>
        constructor
        · intro hj
          refine can_succ.2 (.inr ⟨e, List.mem_of_find?_eq_some hf, fun o => ?_⟩)
          rw [cel]
          by_cases ho : o ∈ Γ.map (t e)
          · exact (ih _).1 (join_yes hj _ (List.mem_map_of_mem ho))
          · refine can_mono (Nat.zero_le _) (can_zero.2 fun K hK d => h0 ?_)
            have : K = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
              have hx := hK hx
              simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hx
              exact ho (List.mem_map.2 ⟨x, hx⟩)
            exact this ▸ d
        · intro hj m hw
          obtain ⟨o, -, ho⟩ := List.mem_map.1 (join_no hj)
          exact (ih _).2 ho m (can_restrict (fun x hx => (List.mem_filter.1 hx).1) hw)
end
/-! ## 2: demands cannot separate "no" from "does not apply" -/
theorem no_and_na_same : seen (fun _ : Unit => some false) = seen (fun _ : Unit => (none : Option Bool)) := by
  funext x y; simp [seen]
/-! ## A silent reading "surely" tells a situation from itself -/
theorem silent_tells_all {S O : Type} (D : Rival.Dist S) (Γ : Set S) (x : S) : heard (fun (_ : S) (_ : O) => False) x x ∧ Meets Γ (heard fun (_ : S) (_ : O) => False) D :=
  ⟨fun _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
/-! ## 4, 13, 18(a) -/
theorem hasLeast_of_finite {S : Type} (D : Set (Set S)) {Γ : Set S} (h : Γ.Finite) : HasLeast D Γ := by
  intro K hK d
  have hf : {L | L ⊆ K ∧ L ∈ D}.Finite := (h.subset hK).finite_subsets.subset fun _ h => h.1
  obtain ⟨L, hL, m⟩ := hf.exists_le_minimal (a := K) ⟨le_rfl, d⟩
  exact ⟨L, hL, m.prop.2, fun P hP k => hP.2 (m.le_of_le ⟨hP.1.trans hL, k⟩ hP.1)⟩
theorem fixed_iff_least {X E O : Type} {t : E → X → O} {D : Set (Set X)} (h0 : ∅ ∉ D) {Γ : Set X} (hΓ : Γ.Finite) (J : Set E) :
    (∀ x ∈ Γ, Met D {y | y ∈ Γ ∧ ∀ e ∈ J, t e y = t e x}) ↔ ∀ K ⊆ Γ, Least D K → ∃ e ∈ J, Splits t e K := by
  constructor
  · intro h K hK l; by_contra hn
    obtain ⟨x, hx⟩ : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ l.1)
    exact h x (hK hx) K (fun y hy => ⟨hK hy, fun e he => by_contra fun c => hn ⟨e, he, y, hy, x, hx, c⟩⟩) l.1
  · intro h x hx K hK d
    obtain ⟨L, hL, l⟩ := hasLeast_of_finite D hΓ K (hK.trans fun _ h => h.1) d
    obtain ⟨e, he, a, ha, b, hb, c⟩ := h L (hL.trans (hK.trans fun _ h => h.1)) l
    exact c (((hK (hL ha)).2 e he).trans ((hK (hL hb)).2 e he).symm)
/-! ## 9: no bound, though each case has its test -/
theorem never_points : (∀ x : ℕ, ∃ e : ℕ, ∀ y, decide (y = e) = decide (x = e) → y = x) ∧
    ∀ n, ¬ Can (fun e y : ℕ => decide (y = e)) (always Set.univ) stay (pairs (seen id)) () n Set.univ := by
  refine ⟨fun x => ⟨x, fun y h => by simpa using h⟩, (never_iff fun _ _ _ => Set.toFinite _).2 ⟨{s | s.2ᶜ.Finite}, by simp, fun s hs => ⟨fun m => ?_, fun i _ => ⟨false, ?_⟩⟩⟩⟩
  · obtain ⟨a, ha, b, hb, hne⟩ := (Set.infinite_of_finite_compl hs).nontrivial
    exact met_pairs.1 m a ha b hb hne
  · refine (hs.union (Set.finite_singleton i)).subset fun x hx => ?_
    by_cases h : x ∈ s.2
    · exact .inr (by_contra fun c => hx ⟨h, by simpa using c⟩)
    · exact .inl h
/-! ## 15 -/
theorem learning_adds_nothing {X E O : Type} (t : E → X → O) (Γ : Set X) (e : E) (o : O) : cell t Γ e o ⊆ Γ := fun _ h => h.1
def flip : Sys Bool Unit Unit := ⟨fun _ _ => (), fun _ x => !x⟩
theorem change_explains : flip.go [()] '' {false} = {true} ∧ ∀ (t : Unit → Bool → Unit) o, cell t {false} () o ≠ {true} :=
  ⟨by simp [Sys.go, flip], fun t o k => by
    have : true ∈ cell t {false} () o := by rw [k]; rfl
    exact absurd (learning_adds_nothing t _ () o this) (by simp)⟩
/-! ## 16 -/
def ovr : Sys (Bool × Bool) Bool Bool := ⟨fun e x => if e then x.2 else x.1, fun e x => if e then x else (false, x.2)⟩
/-- One reading `true` of test `false`: start value told, present value told and different, the reading not taken is still in demand. -/
theorem three_ways : let S : Set (Bool × Bool) := {x | ovr.read false x = true}
    (∀ x ∈ S, x.1 = true) ∧ (∀ x ∈ S, (ovr.act false x).1 = false) ∧ ¬ Quiet S (seen (ovr.read true)) :=
  ⟨fun _ h => h, fun _ _ => rfl, fun h => h (true, true) rfl (true, false) rfl (by simp [seen, ovr])⟩
theorem all_at_once {S E Y A : Type} {M : Sys S E Y} (h : ∀ e e' x, M.read e' (M.act e x) = M.read e' x) (w : List E) (hw : ∀ e, e ∈ w)
    (p : Plan E Y A) (x y : S) (hr : M.out w x = M.out w y) : M.log p x = M.log p y := by
  have map : ∀ (w : List E) x, M.out w x = w.map fun e => M.read e x := by
    intro w; induction w with
    | nil => exact fun _ => rfl
    | cons e w ih => exact fun x => by simp [Sys.out, ih, h]
  have hr : ∀ e, M.read e x = M.read e y := fun e => by rw [map, map] at hr; exact List.map_inj_left.1 hr e (hw e)
  exact (Sys.same_route p x y (by rw [map, map]; exact List.map_congr_left fun e _ => hr e)).2
/-! ## 19 -/
/-- Some outcome leaves nothing in demand. -/
def May {S O : Type} (P : S → O → Prop) (Γ : Set S) (D : Rival.Dist S) : Prop := ∃ o, {w | w ∈ Γ ∧ P w o}.Nonempty ∧ Quiet {w | w ∈ Γ ∧ P w o} D
theorem may_of_meets {S O : Type} {P : S → O → Prop} {Γ : Set S} {D : Rival.Dist S} (h : Meets Γ (heard P) D) {x : S} (hx : x ∈ Γ) (hP : ∃ o, P x o) : May P Γ D :=
  hP.imp fun o k => ⟨⟨x, hx, k⟩, meets_heard_iff.1 h o⟩
theorem may_not_must : let P : Fin 3 → Bool → Prop := fun x o => o = decide (x = 0)
    May P Set.univ (seen id) ∧ ¬ Meets Set.univ (heard P) (seen id) := by
  intro P
  refine ⟨⟨true, ⟨0, by simp [P]⟩, ?_⟩, fun h => h 1 trivial 2 trivial (by simp [seen]) false (by simp [P]) (by simp [P])⟩
  rintro x ⟨-, hx⟩ y ⟨-, hy⟩
  have hx : x = 0 := by simpa [P] using hx
  have hy : y = 0 := by simpa [P] using hy
  simp [seen, hx, hy]
/-- "Always" without "sometimes": the test is never heard. -/
theorem must_not_may : Meets (Set.univ : Set Bool) (heard fun (_ : Bool) (_ : Unit) => False) (seen id) ∧ ¬ May (fun (_ : Bool) (_ : Unit) => False) Set.univ (seen id) :=
  ⟨(silent_tells_all _ _ true).2, fun ⟨_, ⟨_, h⟩, _⟩ => h.2⟩
/-! ## 20: the edition has no function that returns a plan's answer; here is one. -/
def say {X E O A : Type} (t : E → X → O) : Plan E O A → X → A
  | .ret a, _ => a
  | .ask e k, x => say t (k (t e x)) x
theorem right_say {X E O A : Type} {R : X → A → Prop} {t : E → X → O} : ∀ (p : Plan E O A) (Γ : Set X), Right R t p Γ ↔ ∀ x ∈ Γ, R x (say t p x)
  | .ret _, _ => Iff.rfl
  | .ask e k, Γ => by
    simp only [Right, right_say, say, cell]
    exact ⟨fun h x hx => h _ x ⟨hx, rfl⟩, fun h o x hx => hx.2 ▸ h x hx.1⟩
theorem agree {X E O A : Type} {R : X → A → Prop} {t : E → X → O} {p p' : Plan E O A} {Γ : Set X} (h : Right R t p Γ) (h' : Right R t p' Γ)
    {x : X} (hx : x ∈ Γ) (one : ∀ a b, R x a → R x b → a = b) : say t p x = say t p' x :=
  one _ _ ((right_say p Γ).1 h x hx) ((right_say p' Γ).1 h' x hx)
theorem may_differ : let R : Unit → Bool → Prop := fun _ _ => True
    Right R (fun (_ : Unit) x => x) (.ret true) Set.univ ∧ Right R (fun (_ : Unit) x => x) (.ret false) Set.univ ∧
      say (O := Unit) (fun (_ : Unit) x => x) (.ret true) () ≠ say (fun (_ : Unit) x => x) (.ret false) () :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, by simp [say]⟩
end V2
open V in
#eval solve (fun (x : Fin 3) (y : Bool) => x = 1 || (x = 0 && !y) || (x = 2 && y)) [false, true] (fun (e : Fin 3) x => decide (x = e)) [1, 0] 3 [0, 1, 2]
#print axioms V2.solve_sound
#print axioms V2.fixed_iff_least
#print axioms V2.never_points
#print axioms V2.change_explains
#print axioms V2.three_ways
#print axioms V2.all_at_once
#print axioms V2.may_not_must
#print axioms V2.must_not_may
#print axioms V2.right_say
#print axioms V2.agree
#print axioms V2.may_differ
#print axioms V2.no_and_na_same
#print axioms V2.silent_tells_all
