import Further
import Solve
/-! B1: items it leaves missing, tried from its own theory. -/
set_option autoImplicit false
namespace V1
open Acts V
/-! ## 12: a verdict -/
section
variable {X E O Y : Type} [DecidableEq O] {R : X → Y → Bool} {Ys : List Y} {t : E → X → O} {A : List E}
theorem solve_sound [Nonempty Y] (hY : ∀ y, y ∈ Ys) : ∀ (n : ℕ) (Γ : List X),
    (solve R Ys t A n Γ = .yes → WinIn (look t) {e | e ∈ A} (answers (reply fun x y => R x y = true)) n {x | x ∈ Γ}) ∧
    (solve R Ys t A n Γ = .no → ∀ m, ¬ WinIn (look t) {e | e ∈ A} (answers (reply fun x y => R x y = true)) m {x | x ∈ Γ}) := by
  have cel (Γ : List X) (e : E) (o : O) : post (look t) e o {x | x ∈ Γ} = {x | x ∈ Γ.filter fun x => t e x = o} := by
    rw [post_look]; ext x; simp
  have yes (n : ℕ) (Γ : List X) (h : ok R Ys Γ = true) :
      WinIn (look t) {e | e ∈ A} (answers (reply fun x y => R x y = true)) n {x | x ∈ Γ} :=
    CovIn.now (mem_answers_reply.2 ((ok_iff hY).1 h)) n
  have no (Γ : List X) (h : ¬ ok R Ys Γ = true) (hf : A.find? (sep t Γ) = none) (m : ℕ) :
      ¬ WinIn (look t) {e | e ∈ A} (answers (reply fun x y => R x y = true)) m {x | x ∈ Γ} := by
    intro hw
    have hn : {x | x ∈ Γ} ∉ answers (reply fun x y => R x y = true) := fun k => h ((ok_iff hY).2 (mem_answers_reply.1 k))
    obtain ⟨x, hx⟩ : ({x | x ∈ Γ} : Set X).Nonempty := Set.nonempty_iff_ne_empty.2 fun k => hn (k ▸ empty_mem_answers _)
    refine not_cov_of_common (look_still t) (answers_down _) subset_rfl hn (fun e he _ => ⟨t e x, fun y hy => reads_look.2 ?_⟩) hw.cov
    by_contra hne
    exact List.find?_eq_none.1 hf e he (sep_iff.2 ⟨y, hy, x, hx, hne⟩)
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
          refine winIn_succ.2 (.inr ⟨e, List.mem_of_find?_eq_some hf, exact_open _ _ _ _, fun o => ?_⟩)
          rw [cel]
          by_cases ho : o ∈ Γ.map (t e)
          · exact (ih _).1 (join_yes hj _ (List.mem_map_of_mem ho))
          · refine CovIn.now ?_ n
            have : ({x | x ∈ Γ.filter fun x => t e x = o} : Set X) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
              simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hx
              exact ho (List.mem_map.2 ⟨x, hx⟩)
            rw [this]; exact empty_mem_answers _
        · intro hj m hw
          obtain ⟨o, -, ho⟩ := List.mem_map.1 (join_no hj)
          exact (ih _).2 ho m (winIn_restrict (answers_down _) (fun x hx => (List.mem_filter.1 hx).1) hw)
end
/-! ## 15: learning and changing in one model -/
theorem learning_adds_nothing {X E O : Type} {T : Act X E O} (hT : Still T) (e : E) (o : O) (Γ : Set X) : post T e o Γ ⊆ Γ :=
  fun _ h => (hT.mem_post.1 h).1
/-- Doing `true` flips the value, `false` leaves it: after the flip a value impossible before is there. -/
theorem change_explains : let T : Act Bool Bool Unit := exact (fun _ _ => ()) fun e x => e ^^ x
    post T true () {false} = {true} ∧ ∀ (T' : Act Bool Bool Unit) e, Still T' → post T' e () {false} ≠ {true} := by
  refine ⟨?_, fun T' e h k => ?_⟩
  · ext x; constructor
    · rintro ⟨y, rfl, _, h⟩; exact h.symm
    · rintro rfl; exact ⟨false, rfl, rfl, rfl⟩
  · have : true ∈ ({false} : Set Bool) := learning_adds_nothing h e () _ (k ▸ rfl)
    simp at this
/-- The present state fixes the effect of news `P` about the past iff `P` does not split what the change merges. -/
theorem past_news_iff {X : Type} (f : X → X) (P : Set X) : let T : Act X Unit Unit := exact (fun _ _ => ()) fun _ => f
    (∀ Γ Δ, post T () () Γ = post T () () Δ → post T () () (Γ ∩ P) = post T () () (Δ ∩ P)) ↔ ∀ x y, f x = f y → x ∈ P → y ∈ P := by
  intro T
  have hp (Γ : Set X) : post T () () Γ = f '' Γ := by ext; simp [post, T, exact]
  simp only [hp]
  constructor
  · intro h x y e hx
    have := h {x} {y} (by simp [e])
    have hm : f x ∈ f '' ({y} ∩ P) := this ▸ ⟨x, ⟨rfl, hx⟩, rfl⟩
    obtain ⟨_, ⟨rfl, hy⟩, -⟩ := hm; exact hy
  · intro h
    have one : ∀ Γ Δ : Set X, f '' Γ = f '' Δ → f '' (Γ ∩ P) ⊆ f '' (Δ ∩ P) := by
      rintro Γ Δ e _ ⟨x, ⟨hx, hP⟩, rfl⟩
      obtain ⟨y, hy, k⟩ := (e ▸ ⟨x, hx, rfl⟩ : f x ∈ f '' Δ)
      exact ⟨y, ⟨hy, h x y k.symm hP⟩, k⟩
    exact fun Γ Δ e => (one Γ Δ e).antisymm (one Δ Γ e.symm)
/-! ## 16: before, now, and what was not read -/
def rd (e : Bool) (x : Bool × Bool) : Bool := if e then x.2 else x.1
def ef (e : Bool) (x : Bool × Bool) : Bool × Bool := if e then x else (false, x.2)
/-- After reading `true`: the original value is settled as `true`, the present one as `false`, the reading not taken is open. -/
theorem three_ways : let S : Set (Bool × Bool) := {x | rd false x = true}
    (∀ x ∈ S, x.1 = true) ∧ (∀ x ∈ S, (ef false x).1 = false) ∧ S.image (rd true) ∉ told (id : Bool → Bool) := by
  refine ⟨fun x h => h, fun _ _ => rfl, fun h => ?_⟩
  exact absurd (mem_told.1 h true ⟨(true, true), rfl, rfl⟩ false ⟨(true, false), rfl, rfl⟩) (by simp)
/-- The start is carried beside the present: a general criterion for the original value, with no finiteness. -/
theorem origin_iff {X E O Z : Type} [Nonempty Z] (read : E → X → O) (eff : E → X → X) (q : X → Z) (Γ : Set X) (n : ℕ) :
    WinIn (exact (fun e (p : X × X) => read e p.2) fun e p => (p.1, eff e p.2)) Set.univ (told fun p => q p.1) n ((fun x => (x, x)) '' Γ) ↔
      ∃ p : Plan E O, p.Within Set.univ n ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, p.trace read eff x = p.trace read eff y → q x = q y := by
  rw [Plan.winIn_iff]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [Plan.leads_exact_iff (answers_down _) (empty_mem_answers _)]
  have ht : ∀ (p : Plan E O) (a x : X), p.trace (fun e (p : X × X) => read e p.2) (fun e p => (p.1, eff e p.2)) (a, x) = p.trace read eff x ∧
      (p.final (fun e (p : X × X) => read e p.2) (fun e p => (p.1, eff e p.2)) (a, x)).1 = a := by
    intro p; induction p with
    | stop => exact fun _ _ => ⟨rfl, rfl⟩
    | ask e k ih => exact fun a x => ⟨congrArg (List.cons _) (ih _ _ _).1, (ih _ _ _).2⟩
  constructor
  · intro h x hx y hy e
    have := mem_told.1 (h (p.trace read eff x)) _ ⟨_, ⟨x, hx, rfl⟩, (ht p x x).1, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, (ht p y y).1.trans e.symm, rfl⟩
    simpa only [(ht p _ _).2] using this
  · intro h l
    refine mem_told.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, a, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, b, rfl⟩
    simp only [(ht p _ _).2]
    exact h x hx y hy ((ht p x x).1.symm.trans (a.trans (b.symm.trans (ht p y y).1)))
/-! ## 19: possible and guaranteed -/
def May {X E O : Type} (T : Act X E O) (e : E) (Γ : Set X) (I : Set (Set X)) : Prop := ∃ o, (post T e o Γ).Nonempty ∧ post T e o Γ ∈ I
def Must {X E O : Type} (T : Act X E O) (e : E) (Γ : Set X) (I : Set (Set X)) : Prop := Open T e Γ ∧ ∀ o, post T e o Γ ∈ I
theorem Must.may {X E O : Type} {T : Act X E O} {e : E} {Γ : Set X} {I : Set (Set X)} (hΓ : Γ.Nonempty) (h : Must T e Γ I) : May T e Γ I :=
  let ⟨x, hx⟩ := hΓ; let ⟨o, x', k⟩ := h.1 x hx; ⟨o, ⟨x', x, hx, k⟩, h.2 o⟩
theorem must_iff_win {X E O : Type} {T : Act X E O} {e : E} {Γ : Set X} {I : Set (Set X)} (hΓ : Γ ∉ I) :
    (∃ e, Must T e Γ I) ↔ WinIn T Set.univ I 1 Γ := by
  rw [winIn_succ]; exact ⟨fun ⟨e, h⟩ => .inr ⟨e, trivial, h⟩, fun h => (h.resolve_left hΓ).imp fun _ k => k.2⟩
/-- "Is it 0?" among three: it may settle which, and need not. -/
theorem may_not_must : let T : Act (Fin 3) Unit Bool := look fun _ x => decide (x = 0)
    May T () Set.univ (told id) ∧ ¬ Must T () Set.univ (told id) := by
  intro T
  refine ⟨⟨true, ⟨0, by simp [T, post_look]⟩, ?_⟩, fun h => ?_⟩
  · rw [mem_told]; simp only [T, post_look]; simp
  · have := h.2 false
    rw [mem_told] at this
    exact absurd (this 1 (by simp [T, post_look]) 2 (by simp [T, post_look])) (by decide)
/-! ## 20: agreement of runs.  B1's plans end in no reply, so one must be added. -/
def Right {X E O Y : Type} (read : E → X → O) (eff : E → X → X) (R : X → Y → Prop) (Γ : Set X) (p : Plan E O) (say : List (E × O) → Y) : Prop :=
  ∀ x ∈ Γ, R x (say (p.trace read eff x))
theorem agree {X E O Y : Type} {read : E → X → O} {eff : E → X → X} {R : X → Y → Prop} {Γ : Set X} {p p' : Plan E O} {s s' : List (E × O) → Y}
    (h : Right read eff R Γ p s) (h' : Right read eff R Γ p' s') {x : X} (hx : x ∈ Γ) (one : ∀ y y', R x y → R x y' → y = y') :
    s (p.trace read eff x) = s' (p'.trace read eff x) := one _ _ (h x hx) (h' x hx)
/-- Such replies exist for the start iff every record leaves the starts that give it an answer. -/
theorem say_iff {X E O Y : Type} [Nonempty Y] {read : E → X → O} {eff : E → X → X} {R : X → Y → Prop} {Γ : Set X} {p : Plan E O} :
    (∃ s, Right read eff R Γ p s) ↔ ∀ l, {x | x ∈ Γ ∧ p.trace read eff x = l} ∈ answers (reply R) := by
  simp only [mem_answers_reply]
  exact ⟨fun ⟨s, h⟩ l => ⟨s l, fun x hx => hx.2 ▸ h x hx.1⟩, fun h => by choose s hs using h; exact ⟨s, fun x hx => hs _ x ⟨hx, rfl⟩⟩⟩
theorem may_differ : ∃ s s' : List (Unit × Unit) → Bool, Right (fun _ _ => ()) (fun _ x => x) two {1} .stop s ∧
    Right (fun _ _ => ()) (fun _ x => x) two {1} .stop s' ∧ s [] ≠ s' [] :=
  ⟨fun _ => true, fun _ => false, by rintro _ rfl; exact .inl rfl, by rintro _ rfl; exact .inl rfl, by simp⟩
end V1
open V V1
def Rr : Fin 3 → Bool → Bool := fun x y => x = 1 || (x = 0 && !y) || (x = 2 && y)
#eval solve Rr [false, true] (fun (e : Fin 3) x => decide (x = e)) [1, 0] 3 [0, 1, 2]
#eval solve Rr [false, true] (fun (e : Fin 3) x => decide (x = e)) [1] 3 [0, 1, 2]
#eval solve Rr [false, true] (fun (e : Fin 3) x => decide (x = e)) [1, 0] 0 [0, 1, 2]
#print axioms solve_sound
#print axioms solve_ends
#print axioms change_explains
#print axioms past_news_iff
#print axioms three_ways
#print axioms origin_iff
#print axioms must_iff_win
#print axioms may_not_must
#print axioms agree
#print axioms say_iff
#print axioms may_differ
