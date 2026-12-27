import Lists

/-!
# What the edition makes natural, and the examples that must stay constructible
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Acts

variable {X E O Y Z G ι : Type*}

/-! ## Refusals -/

/-- A test that reads `t e x` where that is defined, is blocked elsewhere, and changes nothing. -/
def partly (t : E → X → Option O) : Act X E O := fun e x o x' => t e x = some o ∧ x' = x

theorem partly_still (t : E → X → Option O) : Still (partly t) := fun _ _ _ _ h => h.2
theorem reads_partly {t : E → X → Option O} {e : E} {x : X} {o : O} : Reads (partly t) e x o ↔ t e x = some o :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨x, h, rfl⟩⟩

/-- Seeing refusals is looking at `t` itself. -/
theorem noticing_partly (t : E → X → Option O) : noticing (partly t) = look t := by
  funext e x o x'
  apply propext
  cases o with
  | none =>
    simp only [noticing, reads_partly, look, exact]
    exact ⟨fun h => ⟨Option.eq_none_iff_forall_ne_some.2 h.1, h.2.symm⟩,
      fun h => ⟨Option.eq_none_iff_forall_ne_some.1 h.1, h.2.symm⟩⟩
  | some o => exact and_congr_right fun _ => eq_comm

/-- **Few tests, fixed in advance.**  Tests that change nothing, `n + 1` situations.  If every part on which no test
varies is settled, some `n` tests, done all at once, settle everything. -/
theorem exists_enough_card {t : E → X → O} {I : Set (Set X)} {Γ : Finset X} {n : ℕ} (hn : Γ.card ≤ n + 1)
    (h : ∀ P ⊆ (Γ : Set X), P.Nonempty → (∀ e, ∀ x ∈ P, ∀ y ∈ P, t e x = t e y) → P ∈ I) :
    ∃ w : List E, w.length ≤ n ∧ Enough t {e | e ∈ w} (Γ : Set X) I := by
  classical
  have key : ∀ k, ∃ w : List E, w.length ≤ k ∧
      (Enough t {e | e ∈ w} (Γ : Set X) I ∨ k + 1 ≤ (Γ.image fun x => w.map fun e => t e x).card) := by
    intro k
    induction k with
    | zero =>
      refine ⟨[], le_rfl, ?_⟩
      obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
      · exact .inl fun x hx => by simp at hx
      · exact .inr (Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hx⟩)
    | succ k ih =>
      obtain ⟨w, hw, hk⟩ := ih
      by_cases hE : Enough t {e | e ∈ w} (Γ : Set X) I
      · exact ⟨w, by omega, .inl hE⟩
      · have hk := hk.resolve_left hE
        simp only [Enough, post_joint] at hE
        push Not at hE
        obtain ⟨x, hx, hP⟩ := hE
        have : ∃ e, ∃ a ∈ Γ, ∃ b ∈ Γ, (∀ e ∈ w, t e a = t e b) ∧ t e a ≠ t e b := by
          by_contra hn
          push Not at hn
          refine hP (h _ (fun y hy => hy.1) ⟨x, hx, fun _ _ => rfl⟩ fun e a ha b hb => ?_)
          exact hn e a ha.1 b hb.1 fun e he => (ha.2 e he).trans (hb.2 e he).symm
        obtain ⟨e, a, ha, b, hb, hab, hne⟩ := this
        refine ⟨e :: w, by simpa using hw, .inr ?_⟩
        have hlt : (Γ.image fun x => w.map fun e => t e x).card < (Γ.image fun x => (e :: w).map fun e => t e x).card := by
          have him : (Γ.image fun x => (e :: w).map fun e => t e x).image List.tail = Γ.image fun x => w.map fun e => t e x := by
            rw [Finset.image_image]; rfl
          rw [← him]
          refine lt_of_le_of_ne Finset.card_image_le fun hc => ?_
          have := Finset.card_image_iff.1 hc (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
            (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)) (by simpa using hab)
          exact hne (by simpa using congrArg List.head? this)
        omega
  obtain ⟨w, hw, h' | hc⟩ := key n
  · exact ⟨w, hw, h'⟩
  · refine ⟨w, hw, fun x hx => ?_⟩
    have inj := Finset.card_image_iff.1 (le_antisymm Finset.card_image_le (hn.trans hc))
    rw [post_joint]
    refine h _ (fun y hy => hy.1) ⟨x, hx, fun _ _ => rfl⟩ fun e a ha b hb => ?_
    have hab : a = b := inj ha.1 hb.1 (List.map_congr_left fun e he => (ha.2 e he).trans (hb.2 e he).symm)
    rw [hab]

/-- **Seeing refusals makes choice unnecessary.**  If a strategy settles `n + 1` situations by tests that change nothing
and may be refused, without ever being refused, then `n` tests fixed in advance do, once a refusal can be seen. -/
theorem list_of_win {t : E → X → Option O} {I : Set (Set X)} (hI : Down I) {Γ : Finset X} {n : ℕ}
    (hn : Γ.card ≤ n + 1) (h : Win (partly t) I (Γ : Set X)) :
    ∃ w : List E, w.length ≤ n ∧ Enough t {e | e ∈ w} (Γ : Set X) I := by
  refine exists_enough_card hn fun P hP ⟨x, hx⟩ hs => ?_
  by_contra hno
  refine not_cov_of_common (partly_still t) hI hP hno (fun e _ ho => ?_) h
  obtain ⟨o, h'⟩ := ho x hx
  exact ⟨o, fun y hy => reads_partly.2 ((hs e y hy x hx).trans (reads_partly.1 h'))⟩

/-- A box with contents and a mode; the contents can be read only by the act that fits the mode. -/
def box : Option Bool → Bool × Bool → Option Bool
  | none, x => some x.2
  | some m, x => if m = x.2 then some x.1 else none

/-- A fixed list that is never refused. -/
def Safe (t : E → X → Option O) (w : List E) (Γ : Set X) : Prop := ∀ e ∈ w, ∀ x ∈ Γ, t e x ≠ none

/-- Refusals alone make choice necessary: no effects, at most one reading. -/
theorem refusal_needs_choice : Win (partly box) (told Prod.fst) Set.univ ∧
    ∀ w, Safe box w Set.univ → ¬ Enough box {e | e ∈ w} Set.univ (told Prod.fst) := by
  constructor
  · refine .step _ ⟨none, trivial, fun x _ => ⟨x.2, reads_partly.2 rfl⟩, rfl⟩ ?_
    rintro _ ⟨m, rfl⟩
    have hm : ∀ x ∈ post (partly box) none m Set.univ, x.2 = m := fun x hx =>
      Option.some.inj (reads_partly.1 ((partly_still box).mem_post.1 hx).2)
    refine .step _ ⟨some m, trivial, fun x hx => ⟨x.1, reads_partly.2 (by simp [box, hm x hx])⟩, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    refine .goal (mem_answers_reply.2 ⟨v, fun x hx => ?_⟩)
    have h := (partly_still box).mem_post.1 hx
    simpa [box, hm x h.1] using reads_partly.1 h.2
  · intro w hw h
    rw [enough_told_iff, shows_joint_iff] at h
    obtain ⟨e, he, hne⟩ := h (true, true) trivial (false, true) trivial (by simp)
    cases e with
    | none => exact hne rfl
    | some m => exact hw _ he (true, !m) trivial (by simp [box])

/-! ## Changes that acts cannot see, as a lower bound -/

/-- **A strategy must do an act that sees the difference.**  Exact acts, possibly altering the situation.  If `c` keeps
the readings and the working of every act outside `B`, and `x` and `c x` have different answers about the start, then a
plan that settles both does an act of `B` at `x`. -/
theorem must_do {read : E → X → O} {eff : E → X → X} (B : Set E) (c : X → X)
    (h : ∀ e ∉ B, ∀ x, read e (c x) = read e x ∧ eff e (c x) = c (eff e x)) (p : Plan E O) {q : X → Z} {x : X}
    (hq : q (c x) ≠ q x) (hp : p.trace read eff (c x) = p.trace read eff x → q (c x) = q x) :
    ∃ a ∈ p.trace read eff x, a.1 ∈ B := by
  by_contra hn
  push Not at hn
  exact hq (hp (Plan.unseen (A := Bᶜ) c h p x hn).1)

/-! ## Losing tests -/

/-- **Withstanding `k` losses.**  A finite set of tests still answers after any `k` of them are lost iff any two
situations with different answers are told apart by more than `k` of them. -/
theorem withstands_iff (t : ι → X → O) (q : X → Z) (Γ : Set X) (C : Finset ι) (k : ℕ) :
    (∀ L : Set ι, L.encard ≤ k → Shows (joint t) (↑C \ L) Γ q) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → (k : ℕ∞) < {i | i ∈ C ∧ t i x ≠ t i y}.encard := by
  simp only [shows_joint_iff]
  constructor
  · intro h x hx y hy hne
    by_contra hc
    obtain ⟨i, ⟨hi, hL⟩, hs⟩ := h _ (not_lt.1 hc) x hx y hy hne
    exact hL ⟨hi, hs⟩
  · intro h L hL x hx y hy hne
    by_contra hn
    push Not at hn
    refine absurd (h x hx y hy hne) (not_lt.2 ((Set.encard_le_encard fun i hi => ?_).trans hL))
    by_contra hi'
    exact hi.2 (hn i ⟨hi.1, hi'⟩)

/-! ## Two questions together -/

theorem winIn_inter {T : Act X E O} (hT : Still T) {A : Set E} {I J : Set (Set X)} (hI : Down I) (hJ : Down J) {m : ℕ} :
    ∀ {n : ℕ} {Γ : Set X}, WinIn T A I n Γ → WinIn T A J m Γ → WinIn T A (I ∩ J) (n + m) Γ := by
  have sub (e : E) (o : O) (Γ : Set X) : post T e o Γ ⊆ Γ := fun _ hx => (hT.mem_post.1 hx).1
  have keep : ∀ {m : ℕ} {Γ : Set X}, Γ ∈ I → WinIn T A J m Γ → WinIn T A (I ∩ J) m Γ := by
    intro m
    induction m with
    | zero => exact fun h h' => ⟨h, h'⟩
    | succ m ih =>
      exact fun h h' => winIn_succ.2 ((winIn_succ.1 h').imp (fun k => ⟨h, k⟩) fun ⟨e, he, ho, k⟩ =>
        ⟨e, he, ho, fun o => ih (hI (sub e o _) h) (k o)⟩)
  intro n
  induction n with
  | zero => exact fun h h' => by rw [Nat.zero_add]; exact keep h h'
  | succ n ih =>
    intro Γ h h'
    rcases winIn_succ.1 h with h | ⟨e, he, ho, k⟩
    · exact (keep h h').mono_left (by omega)
    · rw [Nat.add_right_comm]
      exact winIn_succ.2 (.inr ⟨e, he, ho, fun o => ih (k o) (winIn_restrict hJ (sub e o Γ) h')⟩)

/-! ## A limit of the primitive: a public position -/

/-- Position and access put into the situation. -/
def carrying {Q : Type*} (T : Act X E O) (acc : Q → Set E) (nxt : Q → E → O → Q) : Act (Q × X) E O :=
  fun e p o p' => e ∈ acc p.1 ∧ T e p.2 o p'.2 ∧ p'.1 = nxt p.1 e o

/-- An empty state carries no position, so putting the position into the situation is not faithful there: the act that is
not at hand becomes free.  This is why `course` exists beside `steps`. -/
theorem position_is_lost : ∃ (T : Act Unit Unit Empty) (acc : Unit → Set Unit) (nxt : Unit → Unit → Empty → Unit),
    CovIn (steps (carrying T acc nxt) Set.univ) ∅ 1 ({()} ×ˢ ∅) ∧ ¬ CovIn (course T acc nxt) ∅ 1 ((), ∅) := by
  refine ⟨fun _ _ o _ => o.elim, fun _ => ∅, fun _ _ o => o.elim, .inr ⟨_, ⟨(), trivial, ?_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨-, h⟩; exact h.elim
  · rintro _ ⟨o, _⟩; exact o.elim
  · rintro (h | ⟨_, ⟨_, h, _⟩, _⟩) <;> exact h

/-! ## Examples -/

section Examples

/-- Overlapping answers that come from no single-valued answer. -/
def two (x : Fin 3) (y : Bool) : Prop := x = 1 ∨ (x = 0 ∧ y = false) ∨ (x = 2 ∧ y = true)
theorem overlapping : ¬ ∃ (Z : Type) (q : Fin 3 → Z), answers (reply two) = told q := by
  rintro ⟨Z, q, h⟩
  have : Nonempty Z := ⟨q 0⟩
  have h1 : ({0, 1} : Set (Fin 3)) ∈ told q := h ▸ mem_answers_reply.2 ⟨false, by rintro _ (rfl | rfl) <;> simp [two]⟩
  have h2 : ({1, 2} : Set (Fin 3)) ∈ told q := h ▸ mem_answers_reply.2 ⟨true, by rintro _ (rfl | rfl) <;> simp [two]⟩
  have h3 : ({0, 2} : Set (Fin 3)) ∈ told q := by
    have e := (mem_told.1 h1 0 (by simp) 1 (by simp)).trans (mem_told.1 h2 1 (by simp) 2 (by simp))
    refine mem_told.2 ?_
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [rfl, e, e.symm, rfl]
  rw [← h, mem_answers_reply] at h3
  obtain ⟨y, hy⟩ := h3
  have a := hy 0 (by simp)
  have b := hy 2 (by simp)
  cases y <;> simp [two] at a b

/-- Every two share a reply and the three do not. -/
theorem triangle : (∀ x y : Fin 3, ({x, y} : Set (Fin 3)) ∈ answers (reply (· ≠ ·) : Act (Fin 3) (Fin 3) Unit)) ∧
    Set.univ ∉ answers (reply (· ≠ ·) : Act (Fin 3) (Fin 3) Unit) := by
  constructor
  · intro x y
    obtain ⟨z, h1, h2⟩ : ∃ z, x ≠ z ∧ y ≠ z := by revert x y; decide
    exact mem_answers_reply.2 ⟨z, by rintro _ (rfl | rfl) <;> assumption⟩
  · rintro h; obtain ⟨z, h⟩ := mem_answers_reply.1 h; exact h z trivial rfl

/-- Unsettled with no smallest unsettled part. -/
theorem no_least : Set.univ ∉ answers (reply (· ≤ ·) : Act ℕ ℕ Unit) ∧
    ¬ Founded (answers (reply (· ≤ ·) : Act ℕ ℕ Unit)) Set.univ := by
  have hu : Set.univ ∉ answers (reply (· ≤ ·) : Act ℕ ℕ Unit) := fun h =>
    let ⟨y, h⟩ := mem_answers_reply.1 h; absurd (h (y + 1) trivial) (by omega)
  refine ⟨hu, fun h => ?_⟩
  obtain ⟨Q, -, hQ⟩ := h _ subset_rfl hu
  have hn : Q ∉ answers (reply (· ≤ ·) : Act ℕ ℕ Unit) := hQ.prop
  obtain ⟨x, hx⟩ : Q.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hn (h ▸ empty_mem_answers _)
  have : Q \ {x} ∈ (answers (reply (· ≤ ·) : Act ℕ ℕ Unit))ᶜ := fun h => hn <| by
    obtain ⟨y, hy⟩ := mem_answers_reply.1 h
    refine mem_answers_reply.2 ⟨max x y, fun z hz => ?_⟩
    by_cases e : z = x
    · exact e ▸ le_max_left _ _
    · exact (hy z ⟨hz, e⟩).trans (le_max_right _ _)
  exact (hQ.le_of_le this Set.sdiff_subset hx).2 rfl

/-- A lock: `none` reads the mode; a key reads the contents if it fits and spoils them if not. -/
def lockRead : Option Bool → Bool × Bool × Bool → Bool
  | none, x => x.2.1
  | some k, x => x.2.2 && (k == x.2.1) && x.1
def lockEff : Option Bool → Bool × Bool × Bool → Bool × Bool × Bool
  | none, x => x
  | some k, x => (x.1, x.2.1, x.2.2 && (k == x.2.1))

def opener : Plan (Option Bool) Bool := .ask none fun m => .ask (some m) fun _ => .stop

/-- Acts that alter the situation: a strategy tells the contents of every unspoiled box in two readings, and no fixed list
of any length does. -/
theorem choosing_beats_lists :
    (∀ x y, x.2.2 = true → y.2.2 = true → opener.trace lockRead lockEff x = opener.trace lockRead lockEff y → x.1 = y.1) ∧
      ∀ w, ∃ x y, x.2.2 = true ∧ y.2.2 = true ∧ x.1 ≠ y.1 ∧
        readings lockRead lockEff w x = readings lockRead lockEff w y := by
  constructor
  · unfold opener; simp only [Plan.trace]; decide
  · have dead (w : List (Option Bool)) (m : Bool) :
        readings lockRead lockEff w (true, m, false) = readings lockRead lockEff w (false, m, false) := by
      induction w with
      | nil => rfl
      | cons e w ih => cases e <;> simpa [readings, lockRead, lockEff] using ih
    intro w
    suffices h : ∃ m, readings lockRead lockEff w (true, m, true) = readings lockRead lockEff w (false, m, true) by
      obtain ⟨m, h⟩ := h; exact ⟨_, _, rfl, rfl, by simp, h⟩
    induction w with
    | nil => exact ⟨true, rfl⟩
    | cons e w ih =>
      cases e with
      | none => exact ih.imp fun m h => by simpa [readings, lockRead, lockEff] using h
      | some k => exact ⟨!k, by cases k <;> simpa [readings, lockRead, lockEff] using dead w _⟩

/-- Each case has a reading that establishes it, and no strategy ends in all cases. -/
theorem each_not_all : (∀ x : ℕ, ∃ e : ℕ, ∀ y, decide (y = e) = decide (x = e) → y = x) ∧
    ¬ Win (look fun e y : ℕ => decide (y = e)) (told id) Set.univ := by
  refine ⟨fun x => ⟨x, fun y h => by simpa using h⟩, not_cov_iff.2 ⟨{Γ | Γᶜ.Finite}, by simp, fun Γ hΓ => ⟨fun h => ?_, ?_⟩⟩⟩
  · obtain ⟨z, hz⟩ := mem_answers_reply.1 h
    exact Set.infinite_univ ((hΓ.union (Set.finite_singleton z)).subset fun x _ =>
      (em (x ∈ Γ)).elim (fun h => .inr (hz x h)) .inl)
  · rintro _ ⟨e, -, -, rfl⟩
    refine ⟨_, ⟨false, rfl⟩, (hΓ.union (Set.finite_singleton e)).subset fun x hx => ?_⟩
    change x ∉ post (look fun e y : ℕ => decide (y = e)) e false Γ at hx
    rw [post_look] at hx
    by_cases h : x ∈ Γ
    · exact .inr (by by_contra hn; exact hx ⟨h, by simpa using hn⟩)
    · exact .inl h

/-- Two grounds with one content: the same now, different after the same withdrawal; a conclusion with two supports
survives losing one, and one with a single support does not. -/
theorem same_now_apart_later : let T : Act Bool Bool Unit := reply fun x _ => x = true
    standing T Set.univ {true} = standing T Set.univ {true, false} ∧
      standing T Set.univ ({true} \ {true}) = Set.univ ∧ standing T Set.univ ({true, false} \ {true}) = {true} := by
  have h (C : Set Bool) (hC : C.Nonempty) : standing (reply fun (x : Bool) (_ : Bool) => x = true) Set.univ C = {true} := by
    ext x
    constructor
    · rintro ⟨-, hx⟩; obtain ⟨g, hg⟩ := hC; obtain ⟨_, _, h, -⟩ := hx g hg; exact h
    · rintro rfl; exact ⟨trivial, fun g _ => ⟨(), true, rfl, rfl⟩⟩
  refine ⟨(h _ ⟨true, rfl⟩).trans (h _ ⟨true, Or.inl rfl⟩).symm, ?_, h _ ⟨false, Or.inr rfl, by simp⟩⟩
  rw [sdiff_self]; ext x; simp [standing]

/-- "No", "does not apply", "not settled" and "nothing possible" are four conditions on a state, for one act `ask` that
is blocked where the question does not apply. -/
inductive Status | says (b : Bool) | inapplicable | unsettled | impossible deriving DecidableEq, Repr
def status (Γ : List X) (ask : X → Option Bool) : Status :=
  if Γ = [] then .impossible else if ∀ x ∈ Γ, ask x = none then .inapplicable
  else if ∀ x ∈ Γ, ask x = some false then .says false else if ∀ x ∈ Γ, ask x = some true then .says true else .unsettled
theorem four : status [()] (fun _ => some false) = .says false ∧ status [()] (fun _ => none) = .inapplicable ∧
    status [true, false] some = .unsettled ∧ status ([] : List Bool) some = .impossible ∧
      status [()] (fun _ => some ((none : Option Bool).getD false)) = .says false := by decide

end Examples

end Acts

#print axioms Acts.position_is_lost
#print axioms Acts.exists_enough_card
#print axioms Acts.list_of_win
#print axioms Acts.refusal_needs_choice
#print axioms Acts.must_do
#print axioms Acts.withstands_iff
#print axioms Acts.exists_list
#print axioms Acts.choosing_beats_lists
#print axioms Acts.each_not_all
#print axioms Acts.not_cov_iff
#print axioms Acts.record_survives
#print axioms Acts.winIn_inter
