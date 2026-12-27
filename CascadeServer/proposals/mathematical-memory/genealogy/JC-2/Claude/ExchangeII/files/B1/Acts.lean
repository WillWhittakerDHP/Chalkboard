import Mathlib

/-!
# Acts first

One primitive.  An act `T e x o x'`: act `e`, done in situation `x`, may read `o` and leave situation `x'`.  Where
nothing is related the act is **blocked**.  Questions, answers, tests, reports, lists and plans of tests, and grounds are
all defined from acts below.  `Cov`, the closure under reductions of the second proposal, is a tool: it mentions no act.
Only Mathlib is imported.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Acts

universe u

variable {S X E O Y Z G ι : Type*}

/-! ## Tool: finitely deep reduction -/

/-- `R s U`: to settle `s` it is enough to settle every member of `U`. -/
abbrev Red (S : Type*) := S → Set S → Prop

inductive Cov (R : Red S) (G : Set S) : S → Prop
  | goal {s} : s ∈ G → Cov R G s
  | step {s} (U : Set S) : R s U → (∀ u ∈ U, Cov R G u) → Cov R G s

/-- At most `n` reductions deep. -/
def CovIn (R : Red S) (G : Set S) : ℕ → S → Prop
  | 0, s => s ∈ G
  | n + 1, s => s ∈ G ∨ ∃ U, R s U ∧ ∀ u ∈ U, CovIn R G n u

section Tool
variable {R : Red S} {G H : Set S}

theorem CovIn.now {s : S} (h : s ∈ G) : ∀ n, CovIn R G n s
  | 0 => h
  | _ + 1 => .inl h

theorem CovIn.mono_right (h : G ⊆ H) : ∀ {n : ℕ} {s : S}, CovIn R G n s → CovIn R H n s
  | 0, _, hs => h hs
  | _ + 1, _, .inl hs => .inl (h hs)
  | _ + 1, _, .inr ⟨U, hU, k⟩ => .inr ⟨U, hU, fun u hu => (k u hu).mono_right h⟩

/-- Sequence, with costs added. -/
theorem CovIn.seq {m : ℕ} : ∀ {n : ℕ} {s : S}, CovIn R {u | CovIn R G m u} n s → CovIn R G (n + m) s
  | 0, _, h => by rw [Nat.zero_add]; exact h
  | n + 1, s, h => by
    rw [Nat.add_right_comm]
    rcases h with h | ⟨U, hU, k⟩
    · cases m with
      | zero => exact .inl h
      | succ m =>
        have : CovIn R G (m + 1) s := h
        rcases this with h | ⟨U, hU, k⟩
        · exact .inl h
        · refine .inr ⟨U, hU, fun u hu => ?_⟩
          have := CovIn.seq (n := n + 1) (s := u) (.inl (k u hu) : CovIn R {u | CovIn R G m u} (n + 1) u)
          rwa [Nat.add_right_comm] at this
    · exact .inr ⟨U, hU, fun u hu => (k u hu).seq⟩

theorem CovIn.mono_left {n m : ℕ} (h : n ≤ m) {s : S} (hs : CovIn R G n s) : CovIn R G m s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact CovIn.seq (hs.mono_right fun u hu => CovIn.now hu k)

/-- A slower system that follows a faster one: `c` of its steps for each step of the other. -/
theorem CovIn.follow {S' : Type*} {R' : Red S'} {G' : Set S'} {B : S' → S → Prop} {c : ℕ}
    (hG : ∀ p s, B p s → s ∈ G → p ∈ G')
    (hR : ∀ p s U, B p s → R s U → CovIn R' {p' | ∃ u ∈ U, B p' u} c p) :
    ∀ {n : ℕ} {p : S'} {s : S}, B p s → CovIn R G n s → CovIn R' G' (n * c) p
  | 0, p, s, hB, h => by rw [Nat.zero_mul]; exact hG p s hB h
  | n + 1, p, s, hB, h => by
    rcases h with h | ⟨U, hU, k⟩
    · exact CovIn.now (hG p s hB h) _
    · rw [Nat.succ_mul, Nat.add_comm]
      refine CovIn.seq ((hR p s U hB hU).mono_right fun p' hp' => ?_)
      obtain ⟨u, hu, hb⟩ := hp'
      exact CovIn.follow hG hR hb (k u hu)

theorem CovIn.cov : ∀ {n : ℕ} {s : S}, CovIn R G n s → Cov R G s
  | 0, _, h => .goal h
  | _ + 1, _, .inl h => .goal h
  | _ + 1, _, .inr ⟨U, hU, k⟩ => .step U hU fun u hu => (k u hu).cov

/-- Failure: `s` cannot be settled iff it lies in a trap, a set of positions off the goal that no reduction leaves. -/
theorem not_cov_iff {s : S} : ¬ Cov R G s ↔ ∃ C : Set S, s ∈ C ∧ ∀ s ∈ C, s ∉ G ∧ ∀ U, R s U → ∃ u ∈ U, u ∈ C := by
  constructor
  · refine fun h => ⟨{s | ¬ Cov R G s}, h, fun s hs => ⟨fun h => hs (.goal h), fun U hU => ?_⟩⟩
    by_contra hn
    push Not at hn
    exact hs (.step U hU fun u hu => by simpa using hn u hu)
  · rintro ⟨C, hs, hC⟩ h
    induction h with
    | goal h => exact (hC _ hs).1 h
    | step U hU _ ih => obtain ⟨u, hu, hu'⟩ := (hC _ hs).2 U hU; exact ih u hu hu'

/-- If each reduction has finitely many members off the goal, a number of steps can be given in advance. -/
theorem cov_iff_exists (hf : ∀ s U, R s U → (U \ G).Finite) {s : S} : Cov R G s ↔ ∃ n, CovIn R G n s := by
  refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.cov⟩
  induction h with
  | goal h => exact ⟨0, h⟩
  | @step s U hU _ ih =>
    choose! f hf' using ih
    obtain ⟨N, hN⟩ := ((hf s U hU).image f).bddAbove
    refine ⟨N + 1, .inr ⟨U, hU, fun u hu => ?_⟩⟩
    by_cases h : u ∈ G
    exacts [CovIn.now h N, (hf' u hu).mono_left (hN ⟨u, ⟨hu, h⟩, rfl⟩)]

end Tool

/-! ## Tool: smallest members -/

/-- The smallest members of `U` inside `C`. -/
def least (U : Set (Set G)) (C : Set G) : Set (Set G) := {P | P ⊆ C ∧ Minimal (· ∈ U) P}

theorem mem_iff_least {U : Set (Set G)} (hU : IsUpperSet U) {C : Set G} (hC : C.Finite) :
    C ∈ U ↔ (least U C).Nonempty := by
  constructor
  · intro h
    have hf : {P | P ⊆ C ∧ P ∈ U}.Finite := hC.finite_subsets.subset fun P hP => hP.1
    obtain ⟨P, hPC, hP⟩ := hf.exists_le_minimal (a := C) ⟨subset_rfl, h⟩
    exact ⟨P, hPC, hP.prop.2, fun Q hQ hQP => hP.le_of_le ⟨hQP.trans hPC, hQ⟩ hQP⟩
  · rintro ⟨P, hPC, hP⟩; exact hU hPC hP.prop

/-! ## The primitive -/

abbrev Act (X E O : Type*) := E → X → O → X → Prop

/-- `o` may be read by doing `e` at `x`. -/
def Reads (T : Act X E O) (e : E) (x : X) (o : O) : Prop := ∃ x', T e x o x'

/-- `e` is not blocked anywhere in `Γ`. -/
def Open (T : Act X E O) (e : E) (Γ : Set X) : Prop := ∀ x ∈ Γ, ∃ o, Reads T e x o

/-- What is possible once `e` has read `o`. -/
def post (T : Act X E O) (e : E) (o : O) (Γ : Set X) : Set X := {x' | ∃ x ∈ Γ, T e x o x'}

/-- A test proper leaves the situation as it was. -/
def Still (T : Act X E O) : Prop := ∀ e x o x', T e x o x' → x' = x

theorem post_mono (T : Act X E O) (e : E) (o : O) {Γ Δ : Set X} (h : Δ ⊆ Γ) : post T e o Δ ⊆ post T e o Γ :=
  fun _ ⟨x, hx, hT⟩ => ⟨x, h hx, hT⟩

theorem Still.mem_post {T : Act X E O} (hT : Still T) {e : E} {o : O} {Γ : Set X} {x : X} :
    x ∈ post T e o Γ ↔ x ∈ Γ ∧ Reads T e x o :=
  ⟨fun ⟨y, hy, h⟩ => by obtain rfl := hT _ _ _ _ h; exact ⟨hy, _, h⟩,
    fun ⟨hx, x', h⟩ => ⟨x, hx, by obtain rfl := hT _ _ _ _ h; exact h⟩⟩

/-! ## A question is a repertoire of acts, and it is answered where one of them is open -/

/-- The states throughout which some single act of `T` is open. -/
def answers (T : Act X E O) : Set (Set X) := {Γ | ∃ e, Open T e Γ}

/-- The replies to a question: replying `y` is blocked where `y` is not acceptable. -/
def reply (R : X → Y → Prop) : Act X Y Unit := fun y x _ x' => R x y ∧ x' = x

theorem open_reply {R : X → Y → Prop} {y : Y} {Γ : Set X} : Open (reply R) y Γ ↔ ∀ x ∈ Γ, R x y :=
  forall₂_congr fun x _ => ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨(), x, h, rfl⟩⟩

theorem mem_answers_reply {R : X → Y → Prop} {Γ : Set X} : Γ ∈ answers (reply R) ↔ ∃ y, ∀ x ∈ Γ, R x y :=
  exists_congr fun _ => open_reply

def Down (I : Set (Set X)) : Prop := ∀ ⦃Γ Δ⦄, Δ ⊆ Γ → Γ ∈ I → Δ ∈ I

theorem answers_down (T : Act X E O) : Down (answers T) := fun _ _ h ⟨e, he⟩ => ⟨e, fun x hx => he x (h hx)⟩

/-- Restriction is all there is to being a question: the families closed under subsets are the repertoires. -/
theorem down_iff_answers {X : Type u} {I : Set (Set X)} :
    Down I ↔ ∃ (E : Type u) (T : Act X E Unit), I = answers T := by
  constructor
  · refine fun h => ⟨I, reply fun x (Γ : I) => x ∈ Γ.1, Set.ext fun Δ => ?_⟩
    rw [mem_answers_reply]
    exact ⟨fun hΔ => ⟨⟨Δ, hΔ⟩, fun _ hx => hx⟩, fun ⟨Γ, hΓ⟩ => h hΓ Γ.2⟩
  · rintro ⟨E, T, rfl⟩; exact answers_down T

theorem Down.upper {I : Set (Set X)} (h : Down I) : IsUpperSet Iᶜ := fun _ _ hs hn hm => hn (h hs hm)

theorem empty_mem_answers [Nonempty E] (T : Act X E O) : ∅ ∈ answers T :=
  ⟨Classical.arbitrary E, fun _ h => h.elim⟩

theorem not_answered_iff {T : Act X E O} {Γ : Set X} : Γ ∉ answers T ↔ ∀ e, ∃ x ∈ Γ, ∀ o, ¬ Reads T e x o := by
  simp [answers, Open]

/-- The question "what is `q`?". -/
abbrev told (q : X → Z) : Set (Set X) := answers (reply fun x z => q x = z)

theorem mem_told [Nonempty Z] {q : X → Z} {Γ : Set X} : Γ ∈ told q ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x = q y := by
  rw [mem_answers_reply]
  constructor
  · rintro ⟨z, hz⟩ x hx y hy; rw [hz x hx, hz y hy]
  · intro h
    obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary Z, fun _ h => h.elim⟩
    · exact ⟨q x, fun y hy => h y hy x hx⟩

theorem mem_told_of_nonempty {q : X → Z} {Γ : Set X} (hΓ : Γ.Nonempty) :
    Γ ∈ told q ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x = q y :=
  haveI : Nonempty Z := hΓ.nonempty.map q
  mem_told

/-- The smallest parts that leave "what is `q`?" open are the pairs with different answers. -/
theorem least_told [Nonempty Z] (q : X → Z) (Γ P : Set X) :
    P ∈ least (told q)ᶜ Γ ↔ ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ P = {x, y} := by
  have pair {x y : X} (h : q x ≠ q y) : ({x, y} : Set X) ∈ (told q)ᶜ :=
    fun hm => h (mem_told.1 hm x (by simp) y (by simp))
  constructor
  · rintro ⟨hPΓ, hP⟩
    have h := hP.prop
    rw [Set.mem_compl_iff, mem_told] at h
    push Not at h
    obtain ⟨x, hx, y, hy, hne⟩ := h
    have hs : ({x, y} : Set X) ⊆ P := Set.pair_subset hx hy
    exact ⟨x, hPΓ hx, y, hPΓ hy, hne, (hP.le_of_le (pair hne) hs).antisymm hs⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    refine ⟨Set.pair_subset hx hy, pair hne, fun Q hQ hQP => ?_⟩
    replace hQ : Q ∉ told q := hQ
    rw [mem_told] at hQ
    push Not at hQ
    obtain ⟨a, ha, b, hb, hab⟩ := hQ
    rcases hQP ha with rfl | rfl <;> rcases hQP hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Set.pair_subset ha hb
    · exact Set.pair_subset hb ha
    · exact (hab rfl).elim

/-! ## What one act tells -/

/-- `e` done on `Γ` shows `q`: situations in which the same may be read have the same `q`. -/
def Shows (T : Act X E O) (e : E) (Γ : Set X) (q : X → Z) : Prop :=
  ∀ o, ∀ x ∈ Γ, ∀ y ∈ Γ, Reads T e x o → Reads T e y o → q x = q y

theorem shows_iff_post [Nonempty Z] {T : Act X E O} (hT : Still T) {e : E} {Γ : Set X} {q : X → Z} :
    Shows T e Γ q ↔ ∀ o, post T e o Γ ∈ told q := by
  simp only [Shows, mem_told, hT.mem_post]
  exact forall_congr' fun o => ⟨fun h x hx y hy => h x hx.1 y hy.1 hx.2 hy.2, fun h x hx y hy a b => h x ⟨hx, a⟩ y ⟨hy, b⟩⟩

/-- A relational test: each outcome related to `x` may be read, and nothing changes. -/
def rel (P : X → O → Prop) : Act X Unit O := fun _ x o x' => P x o ∧ x' = x

theorem rel_still (P : X → O → Prop) : Still (rel P) := fun _ _ _ _ h => h.2
theorem reads_rel {P : X → O → Prop} {x : X} {o : O} : Reads (rel P) () x o ↔ P x o :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨x, h, rfl⟩⟩

/-- An act with one reading and one effect in each situation. -/
def exact (read : E → X → O) (eff : E → X → X) : Act X E O := fun e x o x' => read e x = o ∧ eff e x = x'

theorem exact_open (read : E → X → O) (eff : E → X → X) (e : E) (Γ : Set X) : Open (exact read eff) e Γ :=
  fun _ _ => ⟨_, _, rfl, rfl⟩

/-- Exact tests that change nothing. -/
abbrev look (t : E → X → O) : Act X E O := exact t fun _ x => x

theorem look_still (t : E → X → O) : Still (look t) := fun _ _ _ _ h => h.2.symm
theorem reads_look {t : E → X → O} {e : E} {x : X} {o : O} : Reads (look t) e x o ↔ t e x = o :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨x, h, rfl⟩⟩

theorem shows_look {t : E → X → O} {e : E} {Γ : Set X} {q : X → Z} :
    Shows (look t) e Γ q ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, t e x = t e y → q x = q y := by
  simp only [Shows, reads_look]
  exact ⟨fun h x hx y hy e => h _ x hx y hy e rfl, fun h o x hx y hy a b => h x hx y hy (a.trans b.symm)⟩

theorem post_look (t : E → X → O) (e : E) (o : O) (Γ : Set X) : post (look t) e o Γ = {x ∈ Γ | t e x = o} :=
  Set.ext fun x => by rw [(look_still t).mem_post, reads_look]; rfl

/-- Two acts in turn are an act. -/
def next {E' O' : Type*} (T : Act X E O) (T' : Act X E' O') : Act X (E × E') (O × O') :=
  fun e x o x' => ∃ y, T e.1 x o.1 y ∧ T' e.2 y o.2 x'

theorem reads_next {E' O' : Type*} {T : Act X E O} {T' : Act X E' O'} (hT : Still T) {e : E × E'} {x : X} {o : O × O'} :
    Reads (next T T') e x o ↔ Reads T e.1 x o.1 ∧ Reads T' e.2 x o.2 :=
  ⟨fun ⟨x', y, h, h'⟩ => by obtain rfl := hT _ _ _ _ h; exact ⟨⟨_, h⟩, _, h'⟩,
    fun ⟨⟨y, h⟩, x', h'⟩ => ⟨x', x, by obtain rfl := hT _ _ _ _ h; exact h, h'⟩⟩

/-- What a second act shows after a first is what it shows on each state that the first can leave. -/
theorem shows_next {E' O' : Type*} {T : Act X E O} {T' : Act X E' O'} (hT : Still T) {e : E} {e' : E'} {Γ : Set X}
    {q : X → Z} : Shows (next T T') (e, e') Γ q ↔ ∀ o, Shows T' e' (post T e o Γ) q := by
  simp only [Shows, reads_next hT, hT.mem_post]
  exact ⟨fun h o o' x hx y hy a b => h (o, o') x hx.1 y hy.1 ⟨hx.2, a⟩ ⟨hy.2, b⟩,
    fun h o x hx y hy a b => h o.1 o.2 x ⟨hx, a.1⟩ y ⟨hy, b.1⟩ a.2 b.2⟩

/-- Seeing that an act is blocked: it then reads `none` and changes nothing. -/
def noticing (T : Act X E O) : Act X E (Option O) := fun e x o x' => match o with
  | some o => T e x o x'
  | none => (∀ o, ¬ Reads T e x o) ∧ x' = x

theorem noticing_open (T : Act X E O) (e : E) (Γ : Set X) : Open (noticing T) e Γ := fun x _ => by
  by_cases h : ∃ o, Reads T e x o
  · obtain ⟨o, x', h⟩ := h; exact ⟨some o, x', h⟩
  · exact ⟨none, x, not_exists.1 h, rfl⟩

theorem shows_noticing {T : Act X E O} {e : E} {Γ : Set X} {q : X → Z} : Shows (noticing T) e Γ q ↔
    Shows T e Γ q ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ o, ¬ Reads T e x o) → (∀ o, ¬ Reads T e y o) → q x = q y := by
  constructor
  · exact fun h => ⟨fun o => h (some o), fun x hx y hy a b => h none x hx y hy ⟨x, a, rfl⟩ ⟨y, b, rfl⟩⟩
  · rintro ⟨h, h'⟩ (_ | o) x hx y hy ⟨_, a⟩ ⟨_, b⟩
    · exact h' x hx y hy a.1 b.1
    · exact h o x hx y hy ⟨_, a⟩ ⟨_, b⟩

/-- Doing all tests of a set at once is one act. -/
def joint (t : ι → X → O) : Act X (Set ι) (ι → Set O) := look fun J x i => {o | i ∈ J ∧ t i x = o}

theorem joint_eq_iff {t : ι → X → O} {J : Set ι} {x y : X} :
    ((fun i => {o | i ∈ J ∧ t i x = o}) = fun i => {o | i ∈ J ∧ t i y = o}) ↔ ∀ i ∈ J, t i x = t i y := by
  constructor
  · intro h i hi
    have : t i x ∈ {o | i ∈ J ∧ t i y = o} := congrFun h i ▸ ⟨hi, rfl⟩
    exact this.2.symm
  · intro h; funext i; ext o
    exact and_congr_right fun hi => by rw [h i hi]

/-- The set `J` of tests settles `I` on `Γ`, asked for the readings that occur. -/
def Enough (t : ι → X → O) (J : Set ι) (Γ : Set X) (I : Set (Set X)) : Prop :=
  ∀ x ∈ Γ, post (joint t) J (fun i => {o | i ∈ J ∧ t i x = o}) Γ ∈ I

theorem post_joint (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) :
    post (joint t) J (fun i => {o | i ∈ J ∧ t i x = o}) Γ = {y | y ∈ Γ ∧ ∀ i ∈ J, t i y = t i x} := by
  rw [joint, post_look]; ext y; exact and_congr_right fun _ => joint_eq_iff

theorem enough_told_iff {t : ι → X → O} {J : Set ι} {Γ : Set X} {q : X → Z} :
    Enough t J Γ (told q) ↔ Shows (joint t) J Γ q := by
  rw [joint, shows_look, Enough]
  simp only [post_joint, joint_eq_iff]
  refine forall₂_congr fun x hx => ?_
  have hne : ({y | y ∈ Γ ∧ ∀ i ∈ J, t i y = t i x} : Set X).Nonempty := ⟨x, hx, fun _ _ => rfl⟩
  rw [mem_told_of_nonempty hne]
  exact ⟨fun h y hy e => h x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => (e i hi).symm⟩,
    fun h a ha b hb => (h a ha.1 fun i hi => (ha.2 i hi).symm).symm.trans (h b hb.1 fun i hi => (hb.2 i hi).symm)⟩

theorem shows_joint_iff {t : ι → X → O} {J : Set ι} {Γ : Set X} {q : X → Z} :
    Shows (joint t) J Γ q ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  rw [joint, shows_look]
  simp only [joint_eq_iff]
  refine forall₄_congr fun x _ y _ => ⟨fun h hne => ?_, fun h e => ?_⟩
  · by_contra hn; push Not at hn; exact hne (h hn)
  · by_contra hne; obtain ⟨i, hi, h'⟩ := h hne; exact h' (e i hi)

/-! ## Grounds are acts too

A ground `g` can be asserted where its content holds and is blocked elsewhere.  What is possible when the grounds `C`
stand is where all of them can be asserted.  Withdrawing a ground is asserting fewer. -/

def standing (T : Act X G O) (Γ : Set X) (C : Set G) : Set X := {x | x ∈ Γ ∧ ∀ g ∈ C, ∃ o, Reads T g x o}

theorem standing_anti (T : Act X G O) (Γ : Set X) : Antitone (standing T Γ) :=
  fun _ _ h _ hx => ⟨hx.1, fun g hg => hx.2 g (h hg)⟩

theorem subset_standing {T : Act X G O} {Γ P : Set X} {C : Set G} :
    P ⊆ standing T Γ C ↔ P ⊆ Γ ∧ ∀ g ∈ C, Open T g P :=
  ⟨fun h => ⟨fun _ hx => (h hx).1, fun g hg _ hx => (h hx).2 g hg⟩, fun h _ hx => ⟨h.1 hx, fun g hg => h.2 g hg _ hx⟩⟩

/-- Every unsettled part of `Γ` contains a smallest one. -/
def Founded (I : Set (Set X)) (Γ : Set X) : Prop := ∀ P ⊆ Γ, P ∉ I → ∃ Q ⊆ P, Minimal (· ∈ Iᶜ) Q

theorem founded_of_finite {I : Set (Set X)} (hI : Down I) {Γ : Set X} (h : Γ.Finite) : Founded I Γ := fun P hP hn =>
  let ⟨Q, hQ, hm⟩ := (mem_iff_least hI.upper (h.subset hP)).1 hn
  ⟨Q, hQ, hm⟩

theorem founded_told [Nonempty Z] (q : X → Z) (Γ : Set X) : Founded (told q) Γ := fun P _ hn => by
  rw [mem_told] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hne⟩ := hn
  obtain ⟨h, h'⟩ := (least_told q P {x, y}).2 ⟨x, hx, y, hy, hne, rfl⟩
  exact ⟨_, h, h'⟩

/-- The grounds `C` settle the question iff each smallest unsettled part blocks one of them. -/
theorem standing_mem_iff {I : Set (Set X)} (hI : Down I) (T : Act X G O) {Γ : Set X} (hΓ : Founded I Γ) (C : Set G) :
    standing T Γ C ∈ I ↔ ∀ P ∈ least Iᶜ Γ, ∃ g ∈ C, ¬ Open T g P := by
  constructor
  · intro h P hP
    by_contra hn
    push Not at hn
    exact hP.2.prop (hI (subset_standing.2 ⟨hP.1, hn⟩) h)
  · intro h
    by_contra hn
    obtain ⟨Q, hQ, hm⟩ := hΓ (standing T Γ C) (fun _ hx => hx.1) hn
    obtain ⟨g, hg, hb⟩ := h Q ⟨fun x hx => (hQ hx).1, hm⟩
    exact hb ((subset_standing.1 hQ).2 g hg)

/-! ## Inquiry: acts chosen as one goes -/

/-- From the state `Γ`, an act of `A` that is not blocked there reduces the task to the states it can leave. -/
def steps (T : Act X E O) (A : Set E) : Red (Set X) :=
  fun Γ U => ∃ e ∈ A, Open T e Γ ∧ U = Set.range fun o => post T e o Γ

/-- The same with a public position, which says which acts are at hand and moves with the readings. -/
def course {Q : Type*} (T : Act X E O) (acc : Q → Set E) (nxt : Q → E → O → Q) : Red (Q × Set X) :=
  fun p U => ∃ e ∈ acc p.1, Open T e p.2 ∧ U = Set.range fun o => (nxt p.1 e o, post T e o p.2)

abbrev Win (T : Act X E O) (I : Set (Set X)) : Set X → Prop := Cov (steps T Set.univ) I
abbrev WinIn (T : Act X E O) (A : Set E) (I : Set (Set X)) (n : ℕ) (Γ : Set X) : Prop := CovIn (steps T A) I n Γ

theorem winIn_succ {T : Act X E O} {A : Set E} {I : Set (Set X)} {n : ℕ} {Γ : Set X} : WinIn T A I (n + 1) Γ ↔
    Γ ∈ I ∨ ∃ e ∈ A, Open T e Γ ∧ ∀ o, WinIn T A I n (post T e o Γ) := by
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, ho, rfl⟩, h⟩; exact ⟨e, he, ho, fun o => h _ ⟨o, rfl⟩⟩
  · rintro ⟨e, he, ho, h⟩; exact ⟨_, ⟨e, he, ho, rfl⟩, by rintro _ ⟨o, rfl⟩; exact h o⟩

/-- Restriction by further evidence keeps success. -/
theorem winIn_restrict {T : Act X E O} {A : Set E} {I : Set (Set X)} (hI : Down I) :
    ∀ {n : ℕ} {Γ Δ : Set X}, Δ ⊆ Γ → WinIn T A I n Γ → WinIn T A I n Δ
  | 0, _, _, h, hw => hI h hw
  | n + 1, Γ, Δ, h, hw => winIn_succ.2 <| (winIn_succ.1 hw).imp (hI h) fun ⟨e, he, ho, k⟩ =>
      ⟨e, he, fun x hx => ho x (h hx), fun o => winIn_restrict hI (post_mono T e o h) (k o)⟩

/-- A part with no answer, on which every act at hand that is open has a reading common to all, is never settled. -/
theorem not_cov_of_common {T : Act X E O} {A : Set E} {I : Set (Set X)} (hT : Still T) (hI : Down I) {Γ P : Set X}
    (hP : P ⊆ Γ) (hn : P ∉ I) (h : ∀ e ∈ A, Open T e P → ∃ o, ∀ x ∈ P, Reads T e x o) : ¬ Cov (steps T A) I Γ := by
  refine not_cov_iff.2 ⟨{Δ | P ⊆ Δ}, hP, fun Δ hΔ => ⟨fun hm => hn (hI hΔ hm), ?_⟩⟩
  rintro _ ⟨e, he, ho, rfl⟩
  obtain ⟨o, h⟩ := h e he fun x hx => ho x (hΔ hx)
  exact ⟨_, ⟨o, rfl⟩, fun x hx => hT.mem_post.2 ⟨hΔ hx, h x hx⟩⟩

/-- A plan of acts.  It carries no replies: a reply is a further act. -/
inductive Plan (E O : Type*)
  | stop : Plan E O
  | ask : E → (O → Plan E O) → Plan E O

namespace Plan

/-- Every branch is unblocked and ends in a state of `I`. -/
def Leads (T : Act X E O) (I : Set (Set X)) : Plan E O → Set X → Prop
  | stop, Γ => Γ ∈ I
  | ask e k, Γ => Open T e Γ ∧ ∀ o, (k o).Leads T I (post T e o Γ)

def Within (A : Set E) : Plan E O → ℕ → Prop
  | stop, _ => True
  | ask _ _, 0 => False
  | ask e k, n + 1 => e ∈ A ∧ ∀ o, (k o).Within A n

theorem winIn_iff {T : Act X E O} {A : Set E} {I : Set (Set X)} :
    ∀ {n : ℕ} {Γ : Set X}, WinIn T A I n Γ ↔ ∃ p : Plan E O, p.Within A n ∧ p.Leads T I Γ
  | 0, Γ => ⟨fun h => ⟨stop, trivial, h⟩, by rintro ⟨_ | _, hw, h⟩; exacts [h, hw.elim]⟩
  | n + 1, Γ => by
    rw [winIn_succ]
    constructor
    · rintro (h | ⟨e, he, ho, h⟩)
      · exact ⟨stop, trivial, h⟩
      · choose k hk using fun o => winIn_iff.1 (h o)
        exact ⟨ask e k, ⟨he, fun o => (hk o).1⟩, ho, fun o => (hk o).2⟩
    · rintro ⟨_ | ⟨e, k⟩, hw, h⟩
      · exact .inl h
      · exact .inr ⟨e, hw.1, h.1, fun o => winIn_iff.2 ⟨k o, hw.2 o, h.2 o⟩⟩

/-- Somewhere on the way that `P` takes while it stays together, a test tells two of its situations apart. -/
def Splits (t : E → X → O) : Plan E O → Set X → Prop
  | stop, _ => False
  | ask e k, P => (∃ x ∈ P, ∃ y ∈ P, t e x ≠ t e y) ∨ ∀ o, (∀ x ∈ P, t e x = o) → (k o).Splits t P

/-- For tests that change nothing, a plan is judged part by part. -/
theorem leads_look_iff {t : E → X → O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) :
    ∀ (p : Plan E O) (Γ : Set X), p.Leads (look t) I Γ ↔ ∀ P ⊆ Γ, P.Nonempty → P ∉ I → p.Splits t P
  | stop, Γ => by
    refine ⟨fun h P hP _ hn => hn (hI hP h), fun h => ?_⟩
    by_contra hn
    refine h Γ subset_rfl (Set.nonempty_iff_ne_empty.2 ?_) hn
    rintro rfl; exact hn h0
  | ask e k, Γ => by
    simp only [Leads, exact_open, true_and, leads_look_iff hI h0 (k _), post_look]
    constructor
    · intro h P hP hne hn
      by_cases hs : ∃ x ∈ P, ∃ y ∈ P, t e x ≠ t e y
      · exact .inl hs
      · exact .inr fun o ho => h o P (fun x hx => ⟨hP hx, ho x hx⟩) hne hn
    · intro h o P hP hne hn
      rcases h P (fun x hx => (hP hx).1) hne hn with ⟨x, hx, y, hy, hxy⟩ | h
      · exact (hxy ((hP hx).2.trans (hP hy).2.symm)).elim
      · exact h o fun x hx => (hP hx).2

end Plan

/-- A finite repertoire of tests that change nothing settles `Γ` iff it splits every unsettled part. -/
theorem exists_winIn_look_iff {t : E → X → O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) (A : Finset E) (Γ : Set X) :
    (∃ n, WinIn (look t) A I n Γ) ↔
      ∀ P ⊆ Γ, P.Nonempty → (∀ e ∈ A, ∀ x ∈ P, ∀ y ∈ P, t e x = t e y) → P ∈ I := by
  classical
  constructor
  · rintro ⟨n, h⟩ P hP ⟨x, hx⟩ hs
    by_contra hn
    refine not_cov_of_common (look_still t) hI hP hn (fun e he _ => ⟨t e x, fun y hy => ?_⟩) h.cov
    exact reads_look.2 (hs e he y hy x hx)
  · have key : ∀ (l : List E), (∀ e ∈ l, e ∈ A) → ∀ Γ : Set X,
        (∀ P ⊆ Γ, P.Nonempty → (∀ e ∈ l, ∀ x ∈ P, ∀ y ∈ P, t e x = t e y) → P ∈ I) →
          WinIn (look t) A I l.length Γ := by
      intro l
      induction l with
      | nil =>
        intro _ Γ h
        obtain rfl | hΓ := Γ.eq_empty_or_nonempty
        exacts [h0, h Γ subset_rfl hΓ (by simp)]
      | cons e l ih =>
        intro hl Γ h
        refine winIn_succ.2 (.inr ⟨e, hl e (by simp), exact_open _ _ _ _, fun o => ?_⟩)
        refine ih (fun e he => hl e (by simp [he])) _ fun P hP hne hs => ?_
        rw [post_look] at hP
        refine h P (fun x hx => (hP hx).1) hne fun e' he' => ?_
        rcases List.mem_cons.1 he' with rfl | he'
        · exact fun x hx y hy => (hP hx).2.trans (hP hy).2.symm
        · exact hs e' he'
    exact fun h => ⟨_, key A.toList (by simp) Γ (by simpa using h)⟩

/-- "Is it `a`?" excludes one situation at a time. -/
theorem card_le_of_indicators [DecidableEq X] {A : Set (X → Bool)} (hA : ∀ p ∈ A, ∃ a, p = fun x => decide (x = a)) :
    ∀ (n : ℕ) (Γ : Finset X), WinIn (look fun (p : X → Bool) x => p x) A (told id) n (Γ : Set X) → Γ.card ≤ n + 1
  | 0, Γ, h => Finset.card_le_one.2 fun x hx y hy => by
      obtain ⟨z, hz⟩ := mem_answers_reply.1 h
      exact (hz x hx).trans (hz y hy).symm
  | n + 1, Γ, h => by
    rcases winIn_succ.1 h with h | ⟨p, hp, -, h⟩
    · exact (card_le_of_indicators hA 0 Γ h).trans (by omega)
    · obtain ⟨a, rfl⟩ := hA p hp
      have h := h false
      rw [post_look] at h
      have := card_le_of_indicators hA n (Γ.erase a) (by convert h using 1; ext x; simp [and_comm])
      have := Finset.pred_card_le_card_erase (s := Γ) (a := a)
      omega

end Acts
