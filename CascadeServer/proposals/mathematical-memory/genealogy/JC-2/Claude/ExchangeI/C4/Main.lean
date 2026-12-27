import Mathlib

/-!
# The smallest Inquiry I could make work

One primitive: an **act** `T e x o x'` — act `e`, performed in situation `x`, may read `o` and leave `x'`.
It may allow several readings, or none (then it cannot be performed there).  Everything else is defined.
Only Mathlib is imported.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Small

variable {X E O Y Z G : Type*}

/-! ## 1. The primitive and the one judgement -/

abbrev Acts (X E O : Type*) := E → X → O → X → Prop

/-- What is possible after act `e` read `o`. -/
def post (T : Acts X E O) (e : E) (o : O) (S : Set X) : Set X := {x' | ∃ x ∈ S, T e x o x'}

/-- `e` can be performed in every situation of `S`. -/
def Open (T : Acts X E O) (e : E) (S : Set X) : Prop := ∀ x ∈ S, ∃ o x', T e x o x'

/-- `S` can be brought into the family of states `I` by finitely many acts on every branch, never blocked. -/
inductive Win (T : Acts X E O) (I : Set (Set X)) : Set X → Prop
  | now {S} : S ∈ I → Win T I S
  | ask {S} (e : E) : Open T e S → (∀ o, Win T I (post T e o S)) → Win T I S

/-- The states resolved by one response, for an acceptability relation. -/
def issue (R : X → Y → Prop) : Set (Set X) := {S | ∃ y, ∀ x ∈ S, R x y}

def Down (I : Set (Set X)) : Prop := ∀ ⦃S S'⦄, S' ⊆ S → S ∈ I → S' ∈ I

/-- Acts that leave the situation as it was. -/
def Still (T : Acts X E O) : Prop := ∀ e x o x', T e x o x' → x' = x

theorem issue_down (R : X → Y → Prop) : Down (issue R) := fun _ _ h ⟨y, hy⟩ => ⟨y, fun x hx => hy x (h hx)⟩

theorem empty_mem_issue_iff (R : X → Y → Prop) : ∅ ∈ issue R ↔ Nonempty Y :=
  ⟨fun ⟨y, _⟩ => ⟨y⟩, fun ⟨y⟩ => ⟨y, fun _ h => h.elim⟩⟩

theorem post_mono (T : Acts X E O) (e : E) (o : O) {S S' : Set X} (h : S' ⊆ S) : post T e o S' ⊆ post T e o S :=
  fun _ ⟨x, hx, hT⟩ => ⟨x, h hx, hT⟩

theorem post_empty (T : Acts X E O) (e : E) (o : O) : post T e o ∅ = ∅ := by ext; simp [post]

theorem Still.post_sub {T : Acts X E O} (hT : Still T) (e : E) (o : O) (S : Set X) : post T e o S ⊆ S := by
  rintro x' ⟨x, hx, h⟩; rw [hT _ _ _ _ h]; exact hx

/-! ## 2. Composition -/

namespace Win
variable {T : Acts X E O} {I J : Set (Set X)}

theorem mono (h : I ⊆ J) {S : Set X} (w : Win T I S) : Win T J S := by
  induction w with
  | now hS => exact .now (h hS)
  | ask e ho _ ih => exact .ask e ho ih

/-- Sequence: `Win T` is idempotent; with `now` and `mono` it is a closure operator on families of states. -/
theorem seq {S : Set X} (w : Win T {S | Win T I S} S) : Win T I S := by
  induction w with
  | now hS => exact hS
  | ask e ho _ ih => exact .ask e ho ih

/-- Restriction by further evidence keeps success, for issues closed under subsets. -/
theorem restrict (hI : Down I) {S S' : Set X} (h : S' ⊆ S) (w : Win T I S) : Win T I S' := by
  induction w generalizing S' with
  | now hS => exact .now (hI h hS)
  | ask e ho _ ih => exact .ask e (fun x hx => ho x (h hx)) fun o => ih o (post_mono T e o h)

/-- What acts preserve can be settled first and kept. -/
theorem keep (hI : ∀ e o, ∀ S ∈ I, post T e o S ∈ I) {S : Set X} (hS : S ∈ I) (w : Win T J S) :
    Win T (I ∩ J) S := by
  induction w with
  | now h => exact .now ⟨hS, h⟩
  | ask e ho _ ih => exact .ask e ho fun o => ih o (hI e o _ hS)

/-- Conjunction, for acts that leave the situation alone. -/
theorem inter (hT : Still T) (hI : Down I) (hJ : Down J) {S : Set X} (w : Win T I S) (w' : Win T J S) :
    Win T (I ∩ J) S := by
  induction w with
  | now h => exact keep (fun e o S hS => hI (hT.post_sub e o S) hS) h w'
  | @ask S e ho _ ih => exact .ask e ho fun o => ih o (w'.restrict hJ (hT.post_sub e o S))

/-- Duality: failure is membership in a family of states that no act can force one out of. -/
theorem not_iff {S : Set X} : ¬ Win T I S ↔
    ∃ L : Set (Set X), S ∈ L ∧ ∀ U ∈ L, U ∉ I ∧ ∀ e, Open T e U → ∃ o, post T e o U ∈ L := by
  constructor
  · intro h
    refine ⟨{U | ¬ Win T I U}, h, fun U hU => ⟨fun h' => hU (.now h'), fun e he => ?_⟩⟩
    by_contra hn
    push Not at hn
    exact hU (.ask e he fun o => by simpa using hn o)
  · rintro ⟨L, hS, hL⟩ w
    induction w with
    | now h => exact (hL _ hS).1 h
    | ask e ho _ ih => obtain ⟨o, h⟩ := (hL _ hS).2 e ho; exact ih o h

/-- Capability 18(b), for relational tests: a part on which every performable test has a common reading, and which has
no common response, is never settled. -/
theorem not_of_inseparable (hI : Down I) {S P : Set X} (hP : P ⊆ S) (hno : P ∉ I)
    (h : ∀ e, (∀ x ∈ P, ∃ o x', T e x o x') → ∃ o, ∀ x ∈ P, T e x o x) : ¬ Win T I S :=
  not_iff.2 ⟨{U | P ⊆ U}, hP, fun U hU => ⟨fun h' => hno (hI hU h'), fun e he =>
    (h e fun x hx => he x (hU hx)).imp fun o ho x hx => ⟨x, hU hx, ho x hx⟩⟩⟩

end Win

/-! ## 3. A question is an act

"Reply `y`" is an act that can be performed exactly where `y` is acceptable.  Then settling a question is reaching the
end without being blocked, and acceptability is not a second primitive. -/

def replying (T : Acts X E O) (R : X → Y → Prop) : Acts (Option X) (E ⊕ Y) (Option O)
  | .inl e, a, o, a' => ∃ x o' x', a = some x ∧ o = some o' ∧ a' = some x' ∧ T e x o' x'
  | .inr y, a, o, a' => ∃ x, a = some x ∧ o = none ∧ a' = none ∧ R x y

/-- Everybody has been replied to. -/
def done : Set (Set (Option X)) := {U | U ⊆ {none}}

theorem question_is_act [Nonempty Y] (T : Acts X E O) (R : X → Y → Prop) (S : Set X) :
    Win T (issue R) S ↔ Win (replying T R) done (some '' S) := by
  constructor
  · intro w
    induction w with
    | @now S h =>
      obtain ⟨y, hy⟩ := h
      refine .ask (.inr y) ?_ fun o => .now ?_
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨none, none, x, rfl, rfl, rfl, hy x hx⟩
      · rintro a' ⟨a, -, x, -, -, h, -⟩; exact h
    | @ask S e ho _ ih =>
      refine .ask (.inl e) ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨o, x', h⟩ := ho x hx
        exact ⟨some o, some x', x, o, x', rfl, rfl, rfl, h⟩
      · rintro (_ | o)
        · refine .now ?_
          rintro a' ⟨a, -, x, o', x', -, h, -⟩; cases h
        · convert ih o using 1
          ext a'
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, x1, o', x', h1, h2, rfl, h⟩
            cases h1; cases h2
            exact ⟨x', ⟨x, hx, h⟩, rfl⟩
          · rintro ⟨x', ⟨x, hx, h⟩, rfl⟩
            exact ⟨some x, ⟨x, hx, rfl⟩, x, o, x', rfl, rfl, rfl, h⟩
  · intro w
    generalize hU : some '' S = U at w
    induction w generalizing S with
    | now h =>
      subst hU
      have : S = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx; have := h ⟨x, hx, rfl⟩; cases this
      subst this
      exact .now ((empty_mem_issue_iff R).2 ‹_›)
    | ask e ho _ ih =>
      subst hU
      cases e with
      | inl e =>
        refine .ask e ?_ fun o => ih (some o) _ ?_
        · intro x hx
          obtain ⟨_, _, x1, o', x', h1, -, -, h⟩ := ho _ ⟨x, hx, rfl⟩
          cases h1; exact ⟨o', x', h⟩
        · ext a'
          constructor
          · rintro ⟨x', ⟨x, hx, h⟩, rfl⟩
            exact ⟨some x, ⟨x, hx, rfl⟩, x, o, x', rfl, rfl, rfl, h⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, x1, o', x', h1, h2, rfl, h⟩
            cases h1; cases h2
            exact ⟨x', ⟨x, hx, h⟩, rfl⟩
      | inr y =>
        refine .now ⟨y, fun x hx => ?_⟩
        obtain ⟨_, _, x1, h1, -, -, h⟩ := ho _ ⟨x, hx, rfl⟩
        cases h1; exact h

/-! ## 4. Strategies as objects -/

inductive Plan (E O Y : Type*)
  | stop : Y → Plan E O Y
  | ask : E → (O → Plan E O Y) → Plan E O Y

namespace Plan

def Good (T : Acts X E O) (R : X → Y → Prop) : Plan E O Y → Set X → Prop
  | stop y, S => ∀ x ∈ S, R x y
  | ask e k, S => Open T e S ∧ ∀ o, (k o).Good T R (post T e o S)

theorem win_iff (T : Acts X E O) (R : X → Y → Prop) (S : Set X) :
    Win T (issue R) S ↔ ∃ p : Plan E O Y, p.Good T R S := by
  constructor
  · intro w
    induction w with
    | now h => exact h.elim fun y hy => ⟨.stop y, hy⟩
    | ask e ho _ ih => choose k hk using ih; exact ⟨.ask e k, ho, hk⟩
  · rintro ⟨p, hp⟩
    induction p generalizing S with
    | stop y => exact .now ⟨y, hp⟩
    | ask e k ih => exact .ask e hp.1 fun o => ih o _ (hp.2 o)

/-- A plan is right on a state iff on each of its situations.  `Win` is not (`Cases` below). -/
theorem good_iff (T : Acts X E O) (R : X → Y → Prop) (p : Plan E O Y) (S : Set X) :
    p.Good T R S ↔ ∀ x ∈ S, p.Good T R {x} := by
  induction p generalizing S with
  | stop y => simp [Good]
  | ask e k ih =>
    constructor
    · rintro ⟨h, h'⟩ x hx
      refine ⟨fun x' hx' => h x' (hx' ▸ hx), fun o => (ih o _).2 fun x' hx' => (ih o _).1 (h' o) x' ?_⟩
      exact post_mono T e o (Set.singleton_subset_iff.2 hx) hx'
    · intro h
      refine ⟨fun x hx => (h x hx).1 x rfl, fun o => (ih o _).2 ?_⟩
      rintro x' ⟨x, hx, hT⟩
      exact (ih o _).1 ((h x hx).2 o) x' ⟨x, rfl, hT⟩

/-- Running a plan where every act has one reading and one effect: the readings, the last situation and the reply. -/
def run (read : E → X → O) (eff : E → X → X) : Plan E O Y → X → List (E × O) × X × Y
  | stop y, x => ([], x, y)
  | ask e k, x => let r := run read eff (k (read e x)) (eff e x); ((e, read e x) :: r.1, r.2)

/-- At most `n` readings on every branch. -/
def Within : Plan E O Y → ℕ → Prop
  | stop _, _ => True
  | ask _ _, 0 => False
  | ask _ k, n + 1 => ∀ o, (k o).Within n

theorem run_length (read : E → X → O) (eff : E → X → X) :
    ∀ (p : Plan E O Y) (n : ℕ), p.Within n → ∀ x, (p.run read eff x).1.length ≤ n
  | stop _, _, _, _ => Nat.zero_le _
  | ask _ _, 0, h, _ => h.elim
  | ask _ _, _ + 1, h, _ => Nat.succ_le_succ (run_length read eff _ _ (h _) _)

end Plan

/-- Exact tests: one reading and one effect per situation. -/
def exact (read : E → X → O) (eff : E → X → X) : Acts X E O := fun e x o x' => read e x = o ∧ eff e x = x'

theorem exact_open (read : E → X → O) (eff : E → X → X) (e : E) (S : Set X) : Open (exact read eff) e S :=
  fun _ _ => ⟨_, _, rfl, rfl⟩

/-- For exact tests, a plan is right iff every run ends in an acceptable reply. -/
theorem Plan.good_exact_iff (read : E → X → O) (eff : E → X → X) (R : X → Y → Prop) (p : Plan E O Y) (S : Set X) :
    p.Good (exact read eff) R S ↔ ∀ x ∈ S, R (p.run read eff x).2.1 (p.run read eff x).2.2 := by
  induction p generalizing S with
  | stop y => rfl
  | ask e k ih =>
    simp only [Plan.Good, exact_open, true_and, ih, Plan.run]
    exact ⟨fun h x hx => h _ _ ⟨x, hx, rfl, rfl⟩, by rintro h _ _ ⟨x, hx, rfl, rfl⟩; exact h x hx⟩

/-! ## 5. Budget, access, original value and fixed lists are situations, not new notions -/

/-- Within `n` acts. -/
def WinIn (T : Acts X E O) (I : Set (Set X)) : ℕ → Set X → Prop
  | 0, S => S ∈ I
  | n + 1, S => S ∈ I ∨ ∃ e, Open T e S ∧ ∀ o, WinIn T I n (post T e o S)

/-- The situation carries a purse; an act needs a coin. -/
def metered (T : Acts X E O) : Acts (X × ℕ) E O := fun e p o p' => p.2 = p'.2 + 1 ∧ T e p.1 o p'.1

theorem WinIn.of_empty {T : Acts X E O} {I : Set (Set X)} (h : ∅ ∈ I) : ∀ n, WinIn T I n ∅
  | 0 => h
  | _ + 1 => .inl h

theorem budget_is_situation (T : Acts X E O) (I : Set (Set X)) (h0 : ∅ ∈ I) (n : ℕ) (S : Set X) :
    WinIn T I n S ↔ Win (metered T) {U | Prod.fst '' U ∈ I} (S ×ˢ {n}) := by
  have fst (S : Set X) (n : ℕ) : Prod.fst '' (S ×ˢ {n}) = S := by ext; simp
  have post_eq (e : E) (o : O) (n : ℕ) (S : Set X) :
      post (metered T) e o (S ×ˢ {n + 1}) = post T e o S ×ˢ {n} := by
    ext ⟨x', m⟩
    constructor
    · rintro ⟨⟨x, m'⟩, ⟨hx, hm⟩, h1, h2⟩
      cases hm; exact ⟨⟨x, hx, h2⟩, by simpa using h1.symm⟩
    · rintro ⟨⟨x, hx, h⟩, hm⟩
      have hm : m = n := hm
      subst hm; exact ⟨(x, m + 1), ⟨hx, rfl⟩, rfl, h⟩
  constructor
  · intro h
    induction n generalizing S with
    | zero => exact .now (by rw [Set.mem_ofPred_eq, fst]; exact h)
    | succ n ih =>
      obtain h | ⟨e, ho, h⟩ := h
      · exact .now (by simpa only [Set.mem_ofPred_eq, fst] using h)
      · refine .ask e ?_ fun o => post_eq e o n S ▸ ih _ (h o)
        rintro ⟨x, m⟩ ⟨hx, hm⟩
        cases hm
        obtain ⟨o, x', h⟩ := ho x hx
        exact ⟨o, (x', n), rfl, h⟩
  · intro w
    generalize hU : S ×ˢ {n} = U at w
    induction w generalizing S n with
    | now h =>
      subst hU
      rw [Set.mem_ofPred_eq, fst] at h
      cases n; exacts [h, .inl h]
    | ask e ho _ ih =>
      subst hU
      obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
      · exact WinIn.of_empty h0 n
      cases n with
      | zero => obtain ⟨_, _, h, -⟩ := ho (x, 0) ⟨hx, rfl⟩; cases h
      | succ n =>
        refine .inr ⟨e, fun x hx => ?_, fun o => ih o n _ (post_eq e o n S).symm⟩
        obtain ⟨o, p, -, h⟩ := ho (x, n + 1) ⟨hx, rfl⟩
        exact ⟨o, _, h⟩

theorem WinIn.win {T : Acts X E O} {I : Set (Set X)} : ∀ {n S}, WinIn T I n S → Win T I S
  | 0, _, h => .now h
  | _ + 1, _, .inl h => .now h
  | _ + 1, _, .inr ⟨e, ho, h⟩ => .ask e ho fun o => (h o).win

/-! ### Several possible readings are ignorance of how the act will turn out -/

section Oracle
open Classical

/-- How every act would turn out next time, blocked acts included. -/
abbrev Turn (X E O : Type*) := E → X → Option (O × X)

def Fits (T : Acts X E O) (c : Turn X E O) : Prop :=
  ∀ e x, (∀ o x', c e x = some (o, x') → T e x o x') ∧ (c e x = none → ∀ o x', ¬ T e x o x')

def fitting (T : Acts X E O) : Set (ℕ → Turn X E O) := {ω | ∀ n, Fits T (ω n)}

/-- Acts with at most one outcome: the situation carries how each later act will turn out. -/
def settled : Acts (X × (ℕ → Turn X E O)) E O :=
  fun e p o p' => p.2 0 e p.1 = some (o, p'.1) ∧ p'.2 = fun n => p.2 (n + 1)

theorem settled_one_outcome (e : E) (p p₁ p₂ : X × (ℕ → Turn X E O)) (o₁ o₂ : O) (h₁ : settled e p o₁ p₁)
    (h₂ : settled e p o₂ p₂) : o₁ = o₂ ∧ p₁ = p₂ := by
  have h := h₁.1.symm.trans h₂.1
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1, Prod.ext h.2 (h₁.2.trans h₂.2.symm)⟩

theorem several_readings_is_situation (T : Acts X E O) (I : Set (Set X)) (S : Set X) :
    Win T I S ↔ Win settled {U | Prod.fst '' U ∈ I} (S ×ˢ fitting T) := by
  obtain ⟨d, hd⟩ : ∃ d, Fits T d := by
    refine ⟨fun e x => if h : ∃ p : O × X, T e x p.1 p.2 then some h.choose else none, fun e x => ⟨?_, ?_⟩⟩
    · intro o x' h
      dsimp only at h
      split_ifs at h with h1
      have := h1.choose_spec
      rw [Option.some.inj h] at this; exact this
    · intro h o x' hT
      dsimp only at h
      rw [dite_eq_left ⟨(o, x'), hT⟩] at h; cases h
  have fst (S : Set X) : Prod.fst '' (S ×ˢ fitting T) = S := by
    ext x
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp.1, fun hx => ⟨(x, fun _ => d), ⟨hx, fun _ => hd⟩, rfl⟩⟩
  have post_eq (e : E) (o : O) (S : Set X) : post settled e o (S ×ˢ fitting T) =
      post T e o S ×ˢ fitting T := by
    ext ⟨x', ω'⟩
    constructor
    · rintro ⟨⟨x, ω⟩, ⟨hx, hω⟩, h1, h2⟩
      cases h2
      exact ⟨⟨x, hx, (hω 0 e x).1 _ _ h1⟩, fun n => hω (n + 1)⟩
    · rintro ⟨⟨x, hx, hT⟩, hω⟩
      refine ⟨(x, fun n => n.casesOn (fun e' y => if e' = e ∧ y = x then some (o, x') else d e' y) ω'),
        ⟨hx, ?_⟩, by simp, rfl⟩
      rintro (_ | n)
      · intro e' y
        change (∀ _ _, (if e' = e ∧ y = x then some (o, x') else d e' y) = _ → _) ∧
          ((if e' = e ∧ y = x then some (o, x') else d e' y) = _ → _)
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨fun _ _ h => by cases h; exact hT, fun h => by cases h⟩
        · exact hd e' y
      · exact hω n
  have open_iff (e : E) (S : Set X) : Open settled e (S ×ˢ fitting T) ↔ Open T e S := by
    constructor
    · intro h x hx
      obtain ⟨o, p, h1, -⟩ := h (x, fun _ => d) ⟨hx, fun _ => hd⟩
      exact ⟨o, _, (hd e x).1 _ _ h1⟩
    · rintro h ⟨x, ω⟩ ⟨hx, hω⟩
      obtain ⟨o, x', hT⟩ := h x hx
      cases hc : ω 0 e x with
      | none => exact ((hω 0 e x).2 hc _ _ hT).elim
      | some p => exact ⟨p.1, (p.2, _), hc, rfl⟩
  constructor
  · intro w
    induction w with
    | @now S h => exact .now (by rw [Set.mem_ofPred_eq, fst]; exact h)
    | @ask S e ho _ ih => exact .ask e ((open_iff e S).2 ho) fun o => post_eq e o S ▸ ih o
  · intro w
    generalize hU : S ×ˢ fitting T = U at w
    induction w generalizing S with
    | now h => subst hU; rw [Set.mem_ofPred_eq, fst] at h; exact .now h
    | ask e ho _ ih =>
      subst hU
      exact .ask e ((open_iff e S).1 ho) fun o => ih o _ (post_eq e o S).symm

end Oracle

/-- The situation carries something the acts do not touch, such as the original value. -/
def carry (Z : Type*) (T : Acts X E O) : Acts (Z × X) E O := fun e p o p' => p.1 = p'.1 ∧ T e p.2 o p'.2

/-- The start of a question about the original value of `q`, and what settles it. -/
def origin (q : X → Z) (S : Set X) : Set (Z × X) := {p | p.2 ∈ S ∧ p.1 = q p.2}
def told : Set (Set (Z × X)) := issue fun p z => p.1 = z

/-- A fixed list of acts. -/
def Fixed (T : Acts X E O) (I : Set (Set X)) : List E → Set X → Prop
  | [], S => S ∈ I
  | e :: w, S => Open T e S ∧ ∀ o, Fixed T I w (post T e o S)

/-- The readings go into a sealed envelope which the situation carries; the inquirer sees only that the act is done. -/
def sealing (T : Acts X E O) : Acts (X × List O) E Unit :=
  fun e p _ p' => ∃ o, T e p.1 o p'.1 ∧ p'.2 = p.2 ++ [o]
def opened (I : Set (Set X)) : Set (Set (X × List O)) := {U | ∀ h, {x | (x, h) ∈ U} ∈ I}

theorem Fixed.of_empty {T : Acts X E O} {I : Set (Set X)} (h : ∅ ∈ I) : ∀ w, Fixed T I w ∅
  | [] => h
  | _ :: w => ⟨fun _ h => h.elim, fun o => (post_empty T _ o).symm ▸ Fixed.of_empty h w⟩

/-- **Fixed lists are strategies with the readings sealed**, so "choosing as you go" is not a second notion either. -/
theorem fixed_is_sealed (T : Acts X E O) (I : Set (Set X)) (h0 : ∅ ∈ I) (S : Set X) :
    (∃ w, Fixed T I w S) ↔ Win (sealing T) (opened I) (S ×ˢ {[]}) := by
  have fib (U : Set (X × List O)) (e : E) (h : List O) (o : O) :
      {x | (x, h ++ [o]) ∈ post (sealing T) e () U} = post T e o {x | (x, h) ∈ U} := by
    ext x'
    constructor
    · rintro ⟨⟨x, h'⟩, hx, o', ho, he⟩
      obtain ⟨rfl, rfl⟩ := by simpa using (List.append_inj' he rfl)
      exact ⟨x, hx, ho⟩
    · rintro ⟨x, hx, ho⟩; exact ⟨(x, h), hx, o, ho, rfl⟩
  have key (U : Set (X × List O)) :
      (∃ w, ∀ h, Fixed T I w {x | (x, h) ∈ U}) ↔ Win (sealing T) (opened I) U := by
    constructor
    · rintro ⟨w, hw⟩
      induction w generalizing U with
      | nil => exact .now hw
      | cons e w ih =>
        refine .ask e ?_ fun _ => ih _ fun h => ?_
        · rintro ⟨x, h⟩ hx
          obtain ⟨o, x', hT⟩ := (hw h).1 x hx
          exact ⟨(), (x', h ++ [o]), o, hT, rfl⟩
        · rcases List.eq_nil_or_concat h with rfl | ⟨h, o, rfl⟩
          · have : {x | (x, []) ∈ post (sealing T) e () U} = ∅ := by
              ext x; simp [post, sealing]
            rw [this]; exact Fixed.of_empty h0 w
          · rw [List.concat_eq_append, fib]; exact (hw h).2 o
    · intro w
      induction w with
      | now h => exact ⟨[], h⟩
      | @ask U e ho _ ih =>
        obtain ⟨w, hw⟩ := ih ()
        refine ⟨e :: w, fun h => ⟨fun x hx => ?_, fun o => fib U e h o ▸ hw _⟩⟩
        obtain ⟨_, ⟨x', _⟩, o, hT, -⟩ := ho (x, h) hx
        exact ⟨o, x', hT⟩
  rw [← key]
  refine exists_congr fun w => ⟨fun hw h => ?_, fun hw => by simpa using hw []⟩
  by_cases e : h = []
  · subst e; simpa using hw
  · have : {x | (x, h) ∈ S ×ˢ {([] : List O)}} = ∅ := by ext; simp [e]
    rw [this]; exact Fixed.of_empty h0 w

theorem Fixed.win {T : Acts X E O} {I : Set (Set X)} : ∀ {w S}, Fixed T I w S → Win T I S
  | [], _, h => .now h
  | e :: _, _, h => .ask e h.1 fun o => (h.2 o).win

/-! ## 6. Smallest members: one lemma, used for unresolved parts and for grounds -/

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

/-- Agreement under every later exclusion (or withdrawal) is having the same smallest members. -/
theorem future_iff_least {U : Set (Set G)} (hU : IsUpperSet U) {C C' : Set G} (hC : C.Finite) (hC' : C'.Finite) :
    (∀ A, C ∩ A ∈ U ↔ C' ∩ A ∈ U) ↔ least U C = least U C' := by
  constructor
  · have key {C C' : Set G} (h : ∀ A, C ∩ A ∈ U ↔ C' ∩ A ∈ U) : least U C ⊆ least U C' := by
      rintro P ⟨hPC, hP⟩
      have h1 : C' ∩ P ∈ U := (h P).1 (by rw [Set.inter_eq_right.2 hPC]; exact hP.prop)
      exact ⟨fun x hx => (hP.le_of_le h1 Set.inter_subset_right hx).1, hP⟩
    exact fun h => (key h).antisymm (key fun A => (h A).symm)
  · intro h A
    have fin {C : Set G} (hC : C.Finite) : C ∩ A ∈ U ↔ ∃ P ∈ least U C, P ⊆ A := by
      rw [mem_iff_least hU (hC.subset Set.inter_subset_left)]
      exact ⟨fun ⟨P, h, m⟩ => ⟨P, ⟨h.trans Set.inter_subset_left, m⟩, h.trans Set.inter_subset_right⟩,
        fun ⟨P, ⟨h, m⟩, hA⟩ => ⟨P, Set.subset_inter h hA, m⟩⟩
    rw [fin hC, fin hC', h]

theorem Down.upper {I : Set (Set X)} (h : Down I) : IsUpperSet Iᶜ := fun _ _ hs hn hm => hn (h hs hm)

/-- For single-answer questions with an answer, the smallest unresolved parts are the pairs with different answers. -/
theorem least_single [Nonempty Z] (q : X → Z) (S P : Set X) :
    P ∈ least (issue fun x z => q x = z)ᶜ S ↔ ∃ x ∈ S, ∃ x' ∈ S, q x ≠ q x' ∧ P = {x, x'} := by
  have pair {x x' : X} (h : q x ≠ q x') : ({x, x'} : Set X) ∈ (issue fun x z => q x = z)ᶜ := by
    rintro ⟨z, hz⟩; exact h ((hz x (by simp)).trans (hz x' (by simp)).symm)
  constructor
  · rintro ⟨hPS, hP⟩
    have : ∃ x ∈ P, ∃ x' ∈ P, q x ≠ q x' := by
      by_contra hn
      push Not at hn
      refine hP.prop ?_
      obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
      · exact (empty_mem_issue_iff _).2 ‹_›
      · exact ⟨q x, fun x' hx' => hn x' hx' x hx⟩
    obtain ⟨x, hx, x', hx', hne⟩ := this
    have hs : ({x, x'} : Set X) ⊆ P := Set.pair_subset hx hx'
    exact ⟨x, hPS hx, x', hPS hx', hne, (hP.le_of_le (pair hne) hs).antisymm hs⟩
  · rintro ⟨x, hx, x', hx', hne, rfl⟩
    refine ⟨Set.pair_subset hx hx', pair hne, fun Q hQ hQP => ?_⟩
    have mem (a b : X) (h : Q ⊆ {a, b}) : a ∈ Q := by
      by_contra ha
      refine hQ ⟨q b, fun c hc => ?_⟩
      obtain rfl | rfl := h hc
      exacts [(ha hc).elim, rfl]
    exact Set.pair_subset (mem x x' hQP) (mem x' x (by rwa [Set.pair_comm]))

/-- Exact undisturbing tests. -/
def reading (t : E → X → O) : Acts X E O := exact t fun _ x => x

theorem reading_still (t : E → X → O) : Still (reading t) := fun _ _ _ _ h => h.2.symm

theorem fixed_reading_iff (t : E → X → O) (I : Set (Set X)) (h0 : Down I) (h1 : ∅ ∈ I) (w : List E) (S : Set X) :
    Fixed (reading t) I w S ↔ ∀ x ∈ S, {x' ∈ S | ∀ e ∈ w, t e x' = t e x} ∈ I := by
  induction w generalizing S with
  | nil =>
    simp only [Fixed, List.not_mem_nil, false_implies, implies_true, and_true, Set.ofPred_mem_eq]
    refine ⟨fun h _ _ => h, fun h => ?_⟩
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    exacts [h1, h x hx]
  | cons e w ih =>
    have hp (o : O) : post (reading t) e o S = {x ∈ S | t e x = o} := by
      ext x'
      constructor
      · rintro ⟨x, hx, h, rfl⟩; exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩; exact ⟨x', hx, h, rfl⟩
    simp only [Fixed, reading, exact_open, true_and]
    change (∀ o, Fixed (reading t) I w (post (reading t) e o S)) ↔ _
    simp only [ih, hp, List.forall_mem_cons]
    constructor
    · intro h x hx
      convert h _ x ⟨hx, rfl⟩ using 1
      ext; simp [and_assoc]
    · rintro h _ x ⟨hx, rfl⟩
      convert h x hx using 1
      ext; simp [and_assoc]

/-- Capability 18(a). -/
theorem fixed_iff_splits (t : E → X → O) {I : Set (Set X)} (hI : Down I) (h1 : ∅ ∈ I) (w : List E) {S : Set X}
    (hS : S.Finite) :
    Fixed (reading t) I w S ↔ ∀ P ∈ least Iᶜ S, ∃ e ∈ w, ∃ x ∈ P, ∃ x' ∈ P, t e x ≠ t e x' := by
  rw [fixed_reading_iff t I hI h1]
  constructor
  · rintro h P ⟨hPS, hP⟩
    by_contra hn
    push Not at hn
    obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
    · exact hP.prop h1
    · exact hP.prop (hI (S := {x' ∈ S | ∀ e ∈ w, t e x' = t e x})
        (fun x' hx' => ⟨hPS hx', fun e he => hn e he x' hx' x hx⟩) (h x (hPS hx)))
  · intro h x hx
    by_contra hn
    obtain ⟨P, hPC, hP⟩ := (mem_iff_least hI.upper (hS.subset (Set.sep_subset _ _))).1 hn
    obtain ⟨e, he, a, ha, b, hb, hab⟩ := h P ⟨fun x hx => (hPC hx).1, hP⟩
    exact hab (((hPC ha).2 e he).trans ((hPC hb).2 e he).symm)

/-- Capability 16, last clause: without disturbance, on a finite state, lists do as well as strategies. -/
theorem win_reading_iff (t : E → X → O) {I : Set (Set X)} (hI : Down I) (h1 : ∅ ∈ I) {S : Set X} (hS : S.Finite) :
    Win (reading t) I S ↔ ∃ w, Fixed (reading t) I w S := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => hw.win⟩
  have hs : ∀ P ∈ least Iᶜ S, ∃ e, ∃ x ∈ P, ∃ x' ∈ P, t e x ≠ t e x' := by
    rintro P ⟨hPS, hP⟩
    by_contra hn
    push Not at hn
    obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
    · exact hP.prop h1
    · exact Win.not_of_inseparable hI hPS hP.prop
        (fun e _ => ⟨t e x, fun x' hx' => ⟨hn e x' hx' x hx, rfl⟩⟩) h
  have hf : (least Iᶜ S).Finite := hS.finite_subsets.subset fun P hP => hP.1
  choose f hf' using hs
  have := hf.fintype
  refine ⟨(Finset.univ : Finset (least Iᶜ S)).toList.map fun P => f P.1 P.2,
    (fixed_iff_splits t hI h1 _ hS).2 fun P hP => ⟨f P hP, ?_, hf' P hP⟩⟩
  exact List.mem_map.2 ⟨⟨P, hP⟩, by simp, rfl⟩

/-! ## 7. Learning, change and withdrawal -/

/-- What a relation does to a state. -/
def im (r : X → X → Prop) (S : Set X) : Set X := {x' | ∃ x ∈ S, r x x'}

/-- Learning is exactly the acts that never add a possibility: then the relation is a restriction. -/
theorem learning_iff (r : X → X → Prop) :
    (∀ S, im r S ⊆ S) ↔ ∃ A : Set X, ∀ S, im r S = S ∩ A := by
  constructor
  · intro h
    have hr : ∀ x x', r x x' → x' = x := fun x x' hx => h {x} ⟨x, rfl, hx⟩
    refine ⟨{x | r x x}, fun S => ?_⟩
    ext x'
    constructor
    · rintro ⟨x, hx, h'⟩; obtain rfl := hr _ _ h'; exact ⟨hx, h'⟩
    · rintro ⟨hx, h'⟩; exact ⟨x', hx, h'⟩
  · rintro ⟨A, hA⟩ S; rw [hA]; exact Set.inter_subset_left

/-- Capability 15, last clause: the present state determines the effect of information `A` about the past exactly when
`A` does not separate situations with the same present. -/
theorem past_iff (f : X → Z) (A : Set X) :
    (∃ F : Set Z → Set Z, ∀ S, f '' (S ∩ A) = F (f '' S)) ↔ ∀ x x', f x = f x' → x ∈ A → x' ∈ A := by
  constructor
  · rintro ⟨F, hF⟩ x x' h hx
    have h1 := hF {x}
    have h2 := hF {x'}
    rw [Set.image_singleton] at h1 h2
    rw [← h, ← h1, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hx), Set.image_singleton] at h2
    obtain ⟨a, ⟨ha, hA⟩, -⟩ : f x ∈ f '' ({x'} ∩ A) := h2 ▸ rfl
    exact ha ▸ hA
  · refine fun h => ⟨fun V => V ∩ f '' A, fun S => ?_⟩
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hA⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, x, hA, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, x', hA, he⟩; exact ⟨x, ⟨hx, h x' x he hA⟩, rfl⟩

/-- Capability 18(d): for a repertoire of later information closed under conjunction, the table of presents is updated
by its own entries, and every record that determines the later presents determines the table. -/
theorem table_updates (f : X → Z) (𝒜 : Set (Set X)) (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) (S S' : Set X)
    (h : ∀ A ∈ 𝒜, f '' (S ∩ A) = f '' (S' ∩ A)) {B : Set X} (hB : B ∈ 𝒜) :
    ∀ A ∈ 𝒜, f '' ((S ∩ B) ∩ A) = f '' ((S' ∩ B) ∩ A) :=
  fun A hA => by rw [Set.inter_assoc, Set.inter_assoc]; exact h _ (h𝒜 B hB A hA)

theorem table_least {K : Type*} (f : X → Z) (𝒜 : Set (Set X)) (κ : Set X → K) (F : K → Set X → Set Z)
    (hF : ∀ S, ∀ A ∈ 𝒜, f '' (S ∩ A) = F (κ S) A) (S S' : Set X) (h : κ S = κ S') :
    ∀ A ∈ 𝒜, f '' (S ∩ A) = f '' (S' ∩ A) := fun A hA => by rw [hF S A hA, hF S' A hA, h]

/-- An entry of a transcript: an act, with its reading or with the reading withdrawn. -/
abbrev Entry (E O : Type*) := E × Option O

def Entry.rel (T : Acts X E O) : Entry E O → X → X → Prop
  | (e, some o), x, x' => T e x o x'
  | (e, none), x, x' => ∃ o, T e x o x'

/-- The state a transcript leaves. -/
def replay (T : Acts X E O) (S : Set X) (h : List (Entry E O)) : Set X := h.foldl (fun S g => im (g.rel T) S) S

/-- **Withdrawing readings only enlarges what is possible**, whatever the acts did. -/
theorem withdraw_reading (T : Acts X E O) {h h' : List (Entry E O)}
    (hh : List.Forall₂ (fun g g' => g' = g ∨ g' = (g.1, none)) h h') {S S' : Set X} (hS : S ⊆ S') :
    replay T S h ⊆ replay T S' h' := by
  induction hh generalizing S S' with
  | nil => exact hS
  | @cons g g' _ _ hg _ ih =>
    refine ih ?_
    rintro x' ⟨x, hx, hr⟩
    refine ⟨x, hS hx, ?_⟩
    obtain rfl | rfl := hg
    · exact hr
    · obtain ⟨e, _ | o⟩ := g
      exacts [hr, ⟨o, hr⟩]

/-- Striking out whole entries only enlarges, if acts leave the situation alone. -/
theorem withdraw_entry {T : Acts X E O} (hT : Still T) {h h' : List (Entry E O)} (hh : h'.Sublist h) {S S' : Set X}
    (hS : S ⊆ S') : replay T S h ⊆ replay T S' h' := by
  have sub (g : Entry E O) (S : Set X) : im (g.rel T) S ⊆ S := by
    rintro x' ⟨x, hx, hr⟩
    obtain ⟨e, _ | o⟩ := g
    · obtain ⟨o, hr⟩ := hr; exact (hT _ _ _ _ hr).symm ▸ hx
    · exact (hT _ _ _ _ hr).symm ▸ hx
  induction hh generalizing S S' with
  | slnil => exact hS
  | cons g _ ih => exact ih ((sub g S).trans hS)
  | cons_cons g _ ih => exact ih fun x' ⟨x, hx, hr⟩ => ⟨x, hS hx, hr⟩

/-- **Grounds that rest on others, or support only jointly, are plain reports about a larger situation.**  `σ C` is
what is possible when the grounds `C` stand; any antitone `σ` will do.  The situation now says which grounds are good,
ground `g` reports that `g` is, and the one background law is `x ∈ σ D`. -/
theorem dependence_is_situation (σ : Set G → Set X) (hσ : Antitone σ) (C : Set G) :
    σ C = Prod.fst '' ({p : X × Set G | p.1 ∈ σ p.2} ∩ ⋂ g ∈ C, {p | g ∈ p.2}) := by
  ext x
  constructor
  · exact fun hx => ⟨(x, C), ⟨hx, by simp⟩, rfl⟩
  · rintro ⟨⟨x, D⟩, ⟨hx, hD⟩, rfl⟩
    exact hσ (fun g hg => by simpa using Set.mem_iInter₂.1 hD g hg) hx

end Small

#print axioms Small.question_is_act
#print axioms Small.budget_is_situation
#print axioms Small.several_readings_is_situation
#print axioms Small.fixed_is_sealed
#print axioms Small.fixed_iff_splits
#print axioms Small.win_reading_iff
#print axioms Small.future_iff_least
#print axioms Small.least_single
#print axioms Small.dependence_is_situation
#print axioms Small.withdraw_reading
#print axioms Small.past_iff
#print axioms Small.table_least
#print axioms Small.Win.inter
#print axioms Small.Win.not_of_inseparable
