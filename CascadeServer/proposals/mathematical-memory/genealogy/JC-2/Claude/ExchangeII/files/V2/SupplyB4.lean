import New
import Prediction
/-! Verifier's attempts to supply missing capabilities from B4's own theory. -/
set_option autoImplicit false
namespace V2.B4S
open B4 Inquiry.Resolution Cascade.Settling Cascade.Settling.Remedies Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests (BoundedDisturbance.Tree)
variable {X Y A ι O E P : Type}

/-! ### 12: a verdict computed from lists; `none` = gave up -/
def verdict (r : X → Y → Bool) (xs : List X) : ℕ → List Y → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | n + 1, y :: ys => if xs.all (r · y) then some true else verdict r xs n ys

theorem verdict_sound (r : X → Y → Bool) (xs : List X) (n : ℕ) (ys : List Y) (hys : ∀ y, (∃ x ∈ xs, r x y) → y ∈ ys)
    (hx : xs ≠ []) (b : Bool) (h : verdict r xs n ys = some b) :
    b = true ↔ {x | x ∈ xs} ∈ mentionSome (fun x y => r x y = true) := by
  have key : ∀ n ys, verdict r xs n ys = some b → (b = true ↔ ∃ y ∈ ys, ∀ x ∈ xs, r x y = true) := by
    intro n ys
    induction ys generalizing n with
    | nil => intro h; cases n <;> simp_all [verdict]
    | cons y ys ih =>
      cases n with
      | zero => intro h; simp [verdict] at h
      | succ n =>
        intro h
        by_cases hc : xs.all (r · y)
        · simp only [verdict, hc, ite_true, Option.some.injEq] at h
          subst h; simp only [true_iff]; exact ⟨y, by simp, by simpa using hc⟩
        · simp only [verdict, hc] at h
          rw [ih n (by simpa using h)]
          simp only [List.all_eq_true] at hc
          simp only [List.mem_cons, exists_eq_or_imp, hc, false_or]
  rw [key n ys h]
  obtain ⟨x0, h0⟩ := List.exists_mem_of_ne_nil xs hx
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, hys y ⟨x0, h0, h x0 h0⟩, h⟩⟩

theorem verdict_returns (r : X → Y → Bool) (xs : List X) (ys : List Y) (n : ℕ) (h : ys.length ≤ n) :
    verdict r xs n ys ≠ none := by
  induction ys generalizing n with
  | nil => cases n <;> simp [verdict]
  | cons y ys ih =>
    obtain _ | n := n
    · simp at h
    · simp only [verdict]; split_ifs
      exacts [by simp, ih n (by simpa using h)]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1] 5 [0, 1, 2]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1, 2] 5 [0, 1, 2]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1, 2] 2 [0, 1, 2]

/-! ### 15: change and learning on one family -/
/-- learning never turns one settled answer into another; a change can. -/
theorem learning_keeps {q : X → A} {S T : Set X} (hT : T ⊆ S) (hne : T.Nonempty) {a b : A} (h : ∀ x ∈ S, q x = a)
    (h' : ∀ x ∈ T, q x = b) : a = b := hne.elim fun x hx => (h x (hT hx)).symm.trans (h' x hx)
theorem change_turns : (∀ x ∈ ({false} : Set Bool), x = false) ∧
    ∀ x ∈ act (fun (_ : Unit) => not) [()] '' {false}, x = true := by simp [act]
/-- the present family determines the effect of learning `I` about the past iff `I` is a union of fibres. -/
theorem past_info_iff (eff : E → X → X) (w : List E) (I : Set X) :
    (∀ S T : Set X, act eff w '' S = act eff w '' T → act eff w '' (S ∩ I) = act eff w '' (T ∩ I)) ↔
      ∀ x y, act eff w x = act eff w y → (x ∈ I → y ∈ I) := by
  constructor
  · intro h x y e hx
    have := (h {x} {y} (by simp only [Set.image_singleton, e])).subset ⟨x, ⟨rfl, hx⟩, rfl⟩
    obtain ⟨z, ⟨rfl, hz⟩, -⟩ := this; exact hz
  · have key (h : ∀ x y, act eff w x = act eff w y → (x ∈ I → y ∈ I)) (S T : Set X)
        (e : act eff w '' S ⊆ act eff w '' T) : act eff w '' (S ∩ I) ⊆ act eff w '' (T ∩ I) := by
      rintro _ ⟨x, ⟨hx, hI⟩, rfl⟩
      obtain ⟨y, hy, he⟩ := e ⟨x, hx, rfl⟩
      exact ⟨y, ⟨hy, h x y he.symm hI⟩, he⟩
    exact fun h S T e => (key h S T e.subset).antisymm (key h T S e.superset)


/-! ### 16 -/
/-- test `false` reads the first bit and clears it; test `true` reads the second. -/
def D16 : Model (Bool × Bool) Bool Bool := ⟨fun e x => if e then x.2 else x.1, fun e x => if e then x else (false, x.2)⟩
theorem three_values : let S := {x | D16.run (preset [false]) x = [true]}
    (∀ x ∈ S, x.1 = true) ∧ (∀ x ∈ S, (D16.final [false] x).1 = false) ∧ S ∉ partIssue (D16.read true) := by
  refine ⟨fun x h => by simpa [Model.run, preset, D16] using h, fun x _ => rfl, fun ⟨a, h⟩ => ?_⟩
  exact absurd ((h (true, true) rfl).trans (h (true, false) rfl).symm) (by decide)

/-! ### 8 -/
def r8 : Option Bool → Bool × Bool → Bool | none, x => x.1 | some j, x => if x.1 = j then x.2 else false
def e8 : Option Bool → Bool × Bool → Bool × Bool | none, x => x | some j, x => if x.1 = j then x else (x.1, false)
def D8 : Model (Bool × Bool) (Option Bool) Bool := ⟨r8, e8⟩
theorem lists_fail (w : List (Option Bool)) : ∃ m, D8.run (preset w) (m, true) = D8.run (preset w) (m, false) := by
  induction w with
  | nil => exact ⟨true, rfl⟩
  | cons e w ih =>
    obtain _ | j := e
    · exact ih.imp fun m h => congrArg (m :: ·) h
    · exact ⟨!j, by cases j <;> simp [Model.run, preset, D8, r8, e8]⟩
def σ8 : Tree (Option Bool) Bool := .ask none fun m => .ask (some m) fun _ => .done ()
theorem strategy_works : ∀ x : Bool × Bool, (D8.run σ8 x).getLast? = some x.2 := by decide
#eval D8.run σ8 (true, true)

/-! ### 11: parity of two bits needs two readings -/
def t2 (i : Bool) (x : Bool × Bool) : Bool := if i then x.2 else x.1
def R2 (x : Bool × Bool) (a : Bool) : Prop := a = xor x.1 x.2
theorem two_suffice : Settleable R2 t2 Set.univ 2 Set.univ :=
  fixed_succ.2 (.inr ⟨false, trivial, fun a => fixed_succ.2 (.inr ⟨true, trivial, fun b => fixed_zero.2
    ⟨xor a b, by rintro x ⟨⟨-, rfl⟩, rfl⟩; rfl⟩⟩)⟩)
theorem one_fails : ¬ Settleable R2 t2 Set.univ 1 Set.univ := by
  rw [fixed_succ]
  rintro (⟨a, h⟩ | ⟨i, -, h⟩)
  · exact absurd ((h (true, true) trivial).symm.trans (h (true, false) trivial)) (by decide)
  · obtain ⟨a, h⟩ := fixed_zero.1 (h true)
    cases i
    · exact absurd ((h (true, true) ⟨trivial, rfl⟩).symm.trans (h (true, false) ⟨trivial, rfl⟩)) (by decide)
    · exact absurd ((h (true, true) ⟨trivial, rfl⟩).symm.trans (h (false, true) ⟨trivial, rfl⟩)) (by decide)

/-! ### 19, with `Outcome` of Prediction.lean -/
def Must (T : E → X → Set (O × X)) (t : Tree E O) (S : Set X) (G : List O → X → Prop) := ∀ x ∈ S, ∀ l z, Outcome T t x l z → G l z
def May (T : E → X → Set (O × X)) (t : Tree E O) (S : Set X) (G : List O → X → Prop) := ∃ x ∈ S, ∃ l z, Outcome T t x l z ∧ G l z
theorem exists_outcome {T : E → X → Set (O × X)} (h : ∀ e x, (T e x).Nonempty) (t : Tree E O) (x : X) : ∃ l z, Outcome T t x l z := by
  induction t generalizing x with
  | done u => exact ⟨[], x, rfl, rfl⟩
  | ask e k ih =>
    obtain ⟨⟨o, y⟩, hy⟩ := h e x
    obtain ⟨l, z, hz⟩ := ih o y
    exact ⟨o :: l, z, o, y, l, hy, rfl, hz⟩
theorem may_of_must {T : E → X → Set (O × X)} (h : ∀ e x, (T e x).Nonempty) {t : Tree E O} {S : Set X} (hS : S.Nonempty)
    {G : List O → X → Prop} (hm : Must T t S G) : May T t S G :=
  let ⟨x, hx⟩ := hS; let ⟨l, z, hz⟩ := exists_outcome h t x; ⟨x, hx, l, z, hz, hm x hx l z hz⟩
/-- in the edition's own example, one spin allows place 1 and does not ensure it. -/
theorem may_not_must : May Chance.T (preset [.spin]) {(true, 0)} (fun _ z => z.2 = 1) ∧
    ¬ Must Chance.T (preset [.spin]) {(true, 0)} (fun _ z => z.2 = 1) := by
  have h1 : Outcome Chance.T (preset [.spin]) (true, 0) [1] (true, 1) := ⟨1, _, [], by simp [Chance.T], rfl, rfl, rfl⟩
  have h2 : Outcome Chance.T (preset [.spin]) (true, 0) [2] (true, 2) := ⟨2, _, [], by simp [Chance.T], rfl, rfl, rfl⟩
  exact ⟨⟨_, rfl, _, _, h1, rfl⟩, fun h => absurd (h _ rfl _ _ h2) (by decide)⟩
/-- NEW.md 2 with what the statement leaves out: every experiment always has an outcome, and three experiments are enough. -/
theorem chance_total : ∀ e x, (Chance.T e x).Nonempty := by
  rintro (_ | i) ⟨b, p⟩ <;> simp only [Chance.T] <;> split_ifs <;> simp
theorem plan_three : ∀ x l z, Outcome Chance.T Chance.plan x l z → l.length ≤ 3 := by
  intro x l z h
  unfold Chance.plan Outcome at h
  obtain ⟨o, y, l, -, rfl, h⟩ := h
  beta_reduce at h
  split_ifs at h
  · obtain ⟨_, _, _, -, rfl, _, _, _, -, rfl, rfl, -⟩ := h; simp
  · obtain ⟨_, _, _, -, rfl, rfl, -⟩ := h; simp
/-- the definition itself is empty-handed: a test without outcomes "settles" everything. -/
theorem settles_nothing_happens (f : Bool → Bool) : SettlesNow (fun (_ : Unit) (_ : Bool) => (∅ : Set (Bool × Bool))) f (preset [()]) := by
  rintro x y l z z' ⟨_, _, _, h, _⟩; exact h.elim

/-! ### 20, with `answer` of Prediction.lean (tests may act on the state) -/
theorem runs_agree {M : Model X E O} {M' : Model X P A} {R : X → Y → Prop} {τ : BoundedDisturbance.Tree E O Y}
    {τ' : BoundedDisturbance.Tree P A Y} {Γ : Set X} (h : ∀ x ∈ Γ, R x (answer M τ x)) (h' : ∀ x ∈ Γ, R x (answer M' τ' x)) {x : X}
    (hx : x ∈ Γ) (h1 : ∀ a b, R x a → R x b → a = b) : answer M τ x = answer M' τ' x := h1 _ _ (h x hx) (h' x hx)
theorem runs_may_differ : let R := fun (x : Bool) (y : Fin 3) => y ≠ if x then 1 else 0
    let M : Model Bool Unit Bool := ⟨fun _ => id, fun _ => id⟩
    let σ : BoundedDisturbance.Tree Unit Bool (Fin 3) := .done 2; let σ' := .ask () fun b => .done (if b then 0 else 1)
    (∀ x, R x (answer M σ x)) ∧ (∀ x, R x (answer M σ' x)) ∧ ∀ x, answer M σ x ≠ answer M σ' x := by
  decide
#print axioms verdict_sound
#print axioms verdict_returns
#print axioms past_info_iff
#print axioms three_values
#print axioms lists_fail
#print axioms strategy_works
#print axioms two_suffice
#print axioms one_fails
#print axioms runs_agree
#print axioms runs_may_differ
#print axioms may_not_must
#print axioms may_of_must
#print axioms chance_total
#print axioms plan_three
end V2.B4S
