import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Reports
set_option autoImplicit false
namespace XP
open Reports (cell rect moves)

/-! ## 1. Concrete policies.  Histories are lists of reports, newest first. -/
section Concrete
variable {X Q O D : Type}

/-- `h` is a possible sequence of reports when `pol` is run on the fixed hidden world `x`. -/
def Run (r : Q → X → O → Prop) (pol : List O → Q ⊕ D) (x : X) : List O → Prop
  | [] => True
  | o :: h => Run r pol x h ∧ ∃ q, pol h = .inl q ∧ r q x o

/-- Total price of the queries made along `h`. -/
def spent (c : Q → ℕ) (pol : List O → Q ⊕ D) : List O → ℕ
  | [] => 0
  | _ :: h => spent c pol h + (match pol h with | .inl q => c q | .inr _ => 0)

/-- On every world of `A` and every possible run: a query can be answered and is affordable,
an answer is right. -/
def Solves (r : Q → X → O → Prop) (ok : X → D → Prop) (c : Q → ℕ) (A : X → Prop) (n : ℕ)
    (pol : List O → Q ⊕ D) : Prop :=
  ∀ x, A x → ∀ h, Run r pol x h →
    (∀ q, pol h = .inl q → (∃ o, r q x o) ∧ spent c pol h + c q ≤ n) ∧
    (∀ d, pol h = .inr d → ok x d)

def Solvable (r : Q → X → O → Prop) (ok : X → D → Prop) (c : Q → ℕ) (A : X → Prop) (n : ℕ) :=
  ∃ pol : List O → Q ⊕ D, Solves r ok c A n pol

/-- Some single answer is right throughout the cell. -/
def Goal (ok : X → D → Prop) (A : X → Prop) : Prop := ∃ d, ∀ x, A x → ok x d

variable {r : Q → X → O → Prop} {ok : X → D → Prop} {c : Q → ℕ} {A : X → Prop} {n : ℕ}
  {pol : List O → Q ⊕ D}

theorem spent_le (s : Solves r ok c A n pol) {x} (hx : A x) :
    ∀ h, Run r pol x h → spent c pol h ≤ n
  | [], _ => Nat.zero_le _
  | o :: h, ⟨hr, q, e, _⟩ => by
      have := ((s x hx h hr).1 q e).2
      simpa [spent, e] using this

theorem length_le (pos : ∀ q, 0 < c q) {x} : ∀ h, Run r pol x h → h.length ≤ spent c pol h
  | [], _ => Nat.zero_le _
  | o :: h, ⟨hr, q, e, _⟩ => by
      have := length_le pos h hr
      have := pos q
      simp only [List.length_cons, spent, e]; omega

/-- Sanity: with positive prices every run has at most `n` queries, and every run can only be
continued to one that stops with a right answer. -/
theorem ends (pos : ∀ q, 0 < c q) (s : Solves r ok c A n pol) {x} (hx : A x) (h) (hr : Run r pol x h) :
    h.length ≤ n ∧ ∃ t d, Run r pol x (t ++ h) ∧ pol (t ++ h) = .inr d ∧ ok x d := by
  have L : ∀ h, Run r pol x h → h.length ≤ n :=
    fun h hr => (length_le pos h hr).trans (spent_le s hx h hr)
  refine ⟨L h hr, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n - h.length = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing h with
  | _ m ih =>
    cases e : pol h with
    | inr d => exact ⟨[], d, hr, e, (s x hx h hr).2 d e⟩
    | inl q =>
      obtain ⟨o, ho⟩ := ((s x hx h hr).1 q e).1
      have hr' : Run r pol x (o :: h) := ⟨hr, q, e, ho⟩
      have := L _ hr'
      simp only [List.length_cons] at this
      obtain ⟨t, d, a, b, g⟩ := ih (n - (o :: h).length) (by simp only [List.length_cons]; omega) (o :: h) hr' rfl
      exact ⟨t ++ [o], d, by simpa using a, by simpa using b, g⟩
end Concrete

/-! ## 2. Priced abstract plans -/
section Plans
variable {S : Type}
inductive WPlan (R : S → ℕ → (S → Prop) → Prop) (G : S → Prop) : S → ℕ → Prop
  | done {s n} : G s → WPlan R G s n
  | step {s U k n m} : R s k U → (∀ u, U u → WPlan R G u n) → k + n ≤ m → WPlan R G s m

variable {R : S → ℕ → (S → Prop) → Prop} {G : S → Prop}
theorem WPlan.mono {s n m} (p : WPlan R G s n) (h : n ≤ m) : WPlan R G s m := by
  cases p with
  | done g => exact .done g
  | step a b l => exact .step a b (l.trans h)

/-- Their unit-cost plans are the priced plans with all prices one. -/
theorem unit_iff (R : S → (S → Prop) → Prop) (G : S → Prop) (s n) :
    Ranks.Plan R G s n ↔ WPlan (fun s k U => k = 1 ∧ R s U) G s n := by
  constructor
  · intro p
    induction p with
    | done g => exact .done g
    | weaken _ ih => exact ih.mono (Nat.le_succ _)
    | step a _ ih => exact .step ⟨rfl, a⟩ ih (by omega)
  · intro p
    have up : ∀ {s n m}, Ranks.Plan R G s n → n ≤ m → Ranks.Plan R G s m := by
      intro s n m p h
      induction h with
      | refl => exact p
      | step _ ih => exact .weaken ih
    induction p with
    | done g => exact up (.done g) (Nat.zero_le _)
    | step a _ l ih => obtain ⟨rfl, a⟩ := a; exact up (.step a ih) (by omega)
end Plans

/-! ## 3. The bridge: concrete policies = plans on cells -/
section Bridge
variable {X Q O D : Type}

def wmoves (r : Q → X → O → Prop) (c : Q → ℕ) (A : X → Prop) (k : ℕ) (U : (X → Prop) → Prop) :=
  ∃ q, k = c q ∧ (∃ x, A x) ∧ (∀ x, A x → ∃ o, r q x o) ∧
    U = fun C => ∃ o, C = cell A (r q) o ∧ ∃ x, C x

inductive Prog (Q O D : Type)
  | leaf : D → Prog Q O D
  | ask : Q → (O → Prog Q O D) → Prog Q O D

def Good (r : Q → X → O → Prop) (ok : X → D → Prop) (c : Q → ℕ) (x : X) : Prog Q O D → ℕ → Prop
  | .leaf d, _ => ok x d
  | .ask q k, n => (∃ o, r q x o) ∧ c q ≤ n ∧ ∀ o, r q x o → Good r ok c x (k o) (n - c q)

def next : Prog Q O D → O → Prog Q O D
  | .leaf d, _ => .leaf d
  | .ask _ k, o => k o
def follow (p : Prog Q O D) : List O → Prog Q O D
  | [] => p
  | o :: h => next (follow p h) o
def head : Prog Q O D → Q ⊕ D
  | .leaf d => .inr d
  | .ask q _ => .inl q

variable {r : Q → X → O → Prop} {ok : X → D → Prop} {c : Q → ℕ}

theorem follow_good {p : Prog Q O D} {x n} (g : Good r ok c x p n) :
    ∀ h, Run r (fun h => head (follow p h)) x h →
      spent c (fun h => head (follow p h)) h ≤ n ∧
      Good r ok c x (follow p h) (n - spent c (fun h => head (follow p h)) h)
  | [], _ => ⟨Nat.zero_le _, g⟩
  | o :: h, ⟨hr, q, e, ho⟩ => by
      obtain ⟨l, g'⟩ := follow_good g h hr
      have hs : spent c (fun h => head (follow p h)) (o :: h) =
          spent c (fun h => head (follow p h)) h + c q := by
        simp only [spent, show head (follow p h) = .inl q from e]
      rw [hs]
      cases f : follow p h with
      | leaf d => simp [f, head] at e
      | ask q' k =>
        simp only [f, head, Sum.inl.injEq] at e
        subst e
        rw [f] at g'
        obtain ⟨_, l', g''⟩ := g'
        simp only [follow, f, next]
        refine ⟨by omega, ?_⟩
        rw [← Nat.sub_sub]
        exact g'' o ho

theorem prog_of_plan {A : X → Prop} {n} (p : WPlan (wmoves r c) (Goal ok) A n) :
    ∃ t : Prog Q O D, ∀ x, A x → ∀ m, n ≤ m → Good r ok c x t m := by
  classical
  induction p with
  | done g => obtain ⟨d, h⟩ := g; exact ⟨.leaf d, fun x hx _ _ => h x hx⟩
  | @step A U k n m a _ l ih =>
    obtain ⟨q, rfl, ⟨x₀, h₀⟩, cov, rfl⟩ := a
    have ih' : ∀ o, (∃ x, cell A (r q) o x) →
        ∃ t : Prog Q O D, ∀ x, cell A (r q) o x → ∀ m, n ≤ m → Good r ok c x t m :=
      fun o ho => ih _ ⟨o, rfl, ho⟩
    obtain ⟨o₀, e₀⟩ := cov x₀ h₀
    obtain ⟨t₀, _⟩ := ih' o₀ ⟨x₀, h₀, e₀⟩
    have : ∀ o, ∃ t : Prog Q O D, ∀ x, cell A (r q) o x → ∀ m, n ≤ m → Good r ok c x t m := by
      intro o
      by_cases ho : ∃ x, cell A (r q) o x
      · exact ih' o ho
      · exact ⟨t₀, fun x hx => (ho ⟨x, hx⟩).elim⟩
    choose f hf using this
    exact ⟨.ask q f, fun x hx m' hm => ⟨cov x hx, by omega,
      fun o ho => hf o x ⟨hx, ho⟩ _ (by omega)⟩⟩

/-- **Bridge.** On a nonempty cell, some history-dependent policy is right on every possible run
within budget `n` iff there is an abstract plan of cost at most `n`. -/
theorem bridge (pos : ∀ q, 0 < c q) {A : X → Prop} (ne : ∃ x, A x) (n : ℕ) :
    Solvable r ok c A n ↔ WPlan (wmoves r c) (Goal ok) A n := by
  constructor
  · rintro ⟨pol, s⟩
    have key : ∀ m h, n - spent c pol h = m → (∃ x, A x ∧ Run r pol x h) →
        WPlan (wmoves r c) (Goal ok) (fun x => A x ∧ Run r pol x h) m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rintro h hm ⟨x, hx, hr⟩
        cases e : pol h with
        | inr d => exact .done ⟨d, fun y hy => (s y hy.1 h hy.2).2 d e⟩
        | inl q =>
          have l := ((s x hx h hr).1 q e).2
          have := pos q
          refine .step (n := m - c q) ⟨q, rfl, ⟨x, hx, hr⟩,
            fun y hy => ((s y hy.1 h hy.2).1 q e).1, rfl⟩ ?_ (by omega)
          rintro C ⟨o, rfl, y, hy⟩
          have E : cell (fun x => A x ∧ Run r pol x h) (r q) o =
              fun x => A x ∧ Run r pol x (o :: h) := by
            funext z
            simp only [cell, Run, e, Sum.inl.injEq, exists_eq_left', and_assoc]
          rw [E] at hy ⊢
          exact ih _ (by omega) (o :: h) (by simp only [spent, e]; omega) ⟨y, hy⟩
    have := key n [] (by simp [spent]) (ne.imp fun x hx => ⟨hx, trivial⟩)
    simpa [Run] using this
  · intro p
    obtain ⟨t, ht⟩ := prog_of_plan p
    refine ⟨fun h => head (follow t h), fun x hx h hr => ?_⟩
    obtain ⟨l, g⟩ := follow_good (ht x hx n le_rfl) h hr
    constructor
    · intro q e
      cases f : follow t h with
      | leaf d => simp [f, head] at e
      | ask q' k =>
        simp only [f, head, Sum.inl.injEq] at e
        subst e
        rw [f] at g
        exact ⟨g.1, by have := g.2.1; omega⟩
    · intro d e
      cases f : follow t h with
      | ask q' k => simp [f, head] at e
      | leaf d' =>
        simp only [f, head, Sum.inr.injEq] at e
        subst e
        rw [f] at g
        exact g

/-- The bridge for the other group's own definitions (unit price). -/
theorem bridge_theirs {A : X → Prop} (ne : ∃ x, A x) (n : ℕ) :
    Solvable r ok (fun _ => 1) A n ↔ Ranks.Plan (moves r) (Goal ok) A n := by
  rw [bridge (fun _ => Nat.one_pos) ne, unit_iff]
  have : wmoves r (fun _ => 1) = fun s k U => k = 1 ∧ moves r s U := by
    funext A k U
    simp only [wmoves, moves, exists_and_left]
  rw [this]
end Bridge

/-! ## 4. Their two-case theorem for actual joint policies -/
section Two
variable {X Y Q P O V D E : Type}

/-- One query touches one coordinate of the fixed pair. -/
def pairRel (r : Q → X → O → Prop) (s : P → Y → V → Prop) : Q ⊕ P → X × Y → O ⊕ V → Prop
  | .inl q, z, .inl o => r q z.1 o
  | .inr p, z, .inr v => s p z.2 v
  | _, _, _ => False

variable {r : Q → X → O → Prop} {s : P → Y → V → Prop} {ok : X → D → Prop} {ok' : Y → E → Prop}

theorem goal_pair {A : X → Prop} {B : Y → Prop} (a : ∃ x, A x) (b : ∃ y, B y) :
    Goal (fun (z : X × Y) (d : D × E) => ok z.1 d.1 ∧ ok' z.2 d.2) (rect A B) ↔
      ProductTrial.both (Goal ok) (Goal ok') (A, B) := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  constructor
  · rintro ⟨d, h⟩
    exact ⟨⟨d.1, fun x' h' => (h (x', y) ⟨h', hy⟩).1⟩, ⟨d.2, fun y' h' => (h (x, y') ⟨hx, h'⟩).2⟩⟩
  · rintro ⟨⟨d, h⟩, ⟨e, h'⟩⟩
    exact ⟨(d, e), fun z hz => ⟨h _ hz.1, h' _ hz.2⟩⟩

theorem cell_inl (A : X → Prop) (B : Y → Prop) (q : Q) (o : O) :
    cell (rect A B) (pairRel r s (.inl q)) (.inl o) = rect (cell A (r q) o) B := by
  funext z; simp only [cell, rect, pairRel, eq_iff_iff]; tauto
theorem cell_inr (A : X → Prop) (B : Y → Prop) (p : P) (v : V) :
    cell (rect A B) (pairRel r s (.inr p)) (.inr v) = rect A (cell B (s p) v) := by
  funext z; simp only [cell, rect, pairRel, eq_iff_iff]; tauto

theorem pair_sim {A : X → Prop} {B : Y → Prop} (a : ∃ x, A x) (b : ∃ y, B y) (n : ℕ) :
    Ranks.Plan (moves (pairRel r s))
      (Goal (fun (z : X × Y) (d : D × E) => ok z.1 d.1 ∧ ok' z.2 d.2)) (rect A B) n ↔
    ProductTrial.J (moves r) (moves s) (Goal ok) (Goal ok') (A, B) n := by
  constructor
  · intro p
    generalize hC : rect A B = C at p
    induction p generalizing A B with
    | done g => subst hC; exact .done ((goal_pair a b).1 g)
    | weaken _ ih => exact .weaken (ih a b hC)
    | step m _ ih =>
      subst hC
      obtain ⟨x, hx⟩ := a
      obtain ⟨y, hy⟩ := b
      obtain ⟨q | p, _, cov, rfl⟩ := m
      · refine .step (.left ⟨q, ⟨x, hx⟩, fun x' h' => ?_, rfl⟩) ?_
        · obtain ⟨o | o, ho⟩ := cov (x', y) ⟨h', hy⟩
          · exact ⟨o, ho⟩
          · exact ho.elim
        · rintro ⟨A', B'⟩ ⟨⟨o, e, x', h'⟩, e'⟩
          dsimp only at e e' h'
          subst e'; subst e
          exact ih _ ⟨.inl o, rfl, (x', y), ⟨h'.1, hy⟩, h'.2⟩ ⟨x', h'⟩ ⟨y, hy⟩ (cell_inl ..).symm
      · refine .step (.right ⟨p, ⟨y, hy⟩, fun y' h' => ?_, rfl⟩) ?_
        · obtain ⟨o | o, ho⟩ := cov (x, y') ⟨hx, h'⟩
          · exact ho.elim
          · exact ⟨o, ho⟩
        · rintro ⟨A', B'⟩ ⟨e', ⟨o, e, y', h'⟩⟩
          dsimp only at e e' h'
          subst e'; subst e
          exact ih _ ⟨.inr o, rfl, (x, y'), ⟨hx, h'.1⟩, h'.2⟩ ⟨x, hx⟩ ⟨y', h'⟩ (cell_inr ..).symm
  · intro p
    generalize hC : (A, B) = C at p
    induction p generalizing A B with
    | done g => subst hC; exact .done ((goal_pair a b).2 g)
    | weaken _ ih => exact .weaken (ih a b hC)
    | step m _ ih =>
      obtain ⟨x, hx⟩ := a
      obtain ⟨y, hy⟩ := b
      cases m with
      | left m =>
        cases hC
        obtain ⟨q, _, cov, rfl⟩ := m
        refine .step ⟨.inl q, ⟨(x, y), hx, hy⟩, fun z hz => ?_, rfl⟩ ?_
        · obtain ⟨o, ho⟩ := cov z.1 hz.1
          exact ⟨.inl o, ho⟩
        · rintro C ⟨o | o, rfl, z, hz⟩
          · rw [cell_inl] at hz ⊢
            exact ih (_, _) ⟨⟨o, rfl, z.1, hz.1⟩, rfl⟩ ⟨z.1, hz.1⟩ ⟨y, hy⟩ rfl
          · exact hz.2.elim
      | right m =>
        cases hC
        obtain ⟨q, _, cov, rfl⟩ := m
        refine .step ⟨.inr q, ⟨(x, y), hx, hy⟩, fun z hz => ?_, rfl⟩ ?_
        · obtain ⟨o, ho⟩ := cov z.2 hz.2
          exact ⟨.inr o, ho⟩
        · rintro C ⟨o | o, rfl, z, hz⟩
          · exact hz.2.elim
          · rw [cell_inr] at hz ⊢
            exact ih (_, _) ⟨rfl, ⟨o, rfl, z.2, hz.2⟩⟩ ⟨x, hx⟩ ⟨z.2, hz.2⟩ rfl

/-- **Their headline, for real policies on a fixed hidden pair.** -/
theorem joint_policies {A : X → Prop} {B : Y → Prop} (a : ∃ x, A x) (b : ∃ y, B y) (n : ℕ) :
    Solvable (pairRel r s) (fun (z : X × Y) (d : D × E) => ok z.1 d.1 ∧ ok' z.2 d.2)
      (fun _ => 1) (rect A B) n ↔
    ∃ i j, Solvable r ok (fun _ => 1) A i ∧ Solvable s ok' (fun _ => 1) B j ∧ i + j ≤ n := by
  have ab : ∃ z, rect A B z := by
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b; exact ⟨(x, y), hx, hy⟩
  rw [bridge_theirs ab, pair_sim a b, Reports.joint]
  simp only [bridge_theirs a, bridge_theirs b]

/-- **Boundary failure.** With no possible first world, `Reports.joint` still charges for the
second case, though every policy on the (empty) set of pairs succeeds free. -/
theorem empty_gap :
    let r : Unit → Bool → Bool → Prop := fun _ x o => o = x
    let ok : Bool → Bool → Prop := fun x d => d = x
    Solvable (pairRel r r) (fun (z : Bool × Bool) (d : Bool × Bool) => ok z.1 d.1 ∧ ok z.2 d.2)
      (fun _ => 1) (rect (fun _ => False) (fun _ => True)) 0 ∧
    ¬ ProductTrial.J (moves r) (moves r) (Goal ok) (Goal ok)
      ((fun _ => False), (fun _ => True)) 0 := by
  refine ⟨⟨fun _ => .inr (true, true), fun x hx => hx.1.elim⟩, fun p => ?_⟩
  cases p with
  | done g =>
    obtain ⟨_, d, h⟩ := g
    have h1 := h true trivial
    have h2 := h false trivial
    simp_all
end Two

/-! ## 5. Any family of cases, priced queries, and goals needing only some of the cases -/
section Family
variable {ι : Type} [DecidableEq ι] {S : ι → Type}
  {R : ∀ i, S i → ℕ → (S i → Prop) → Prop} {G : ∀ i, S i → Prop}

def FMove (R : ∀ i, S i → ℕ → (S i → Prop) → Prop) (s : ∀ i, S i) (k : ℕ)
    (W : (∀ i, S i) → Prop) : Prop :=
  ∃ i U, R i (s i) k U ∧ W = fun t => ∃ u, U u ∧ t = Function.update s i u

theorem run_one {H : (∀ i, S i) → Prop} (i : ι) {n k : ℕ} {x : S i} (p : WPlan (R i) (G i) x k) :
    ∀ s : ∀ i, S i, s i = x → (∀ u, G i u → WPlan (FMove R) H (Function.update s i u) n) →
      WPlan (FMove R) H s (k + n) := by
  induction p with
  | done g =>
    rintro s rfl f
    have := f _ g
    rw [Function.update_eq_self] at this
    exact this.mono (by omega)
  | @step _ _ k' n' m' a _ l ih =>
    rintro s rfl f
    refine .step (n := n' + n) ⟨i, _, a, rfl⟩ ?_ (by omega)
    rintro _ ⟨u, hu, rfl⟩
    exact ih u hu _ (Function.update_self ..) fun v hv => by
      rw [Function.update_idem]; exact f v hv

theorem run_all {H : (∀ i, S i) → Prop} (a : ι → ℕ) (m : ℕ) (T : Finset ι) :
    ∀ s : ∀ i, S i, (∀ i ∈ T, WPlan (R i) (G i) (s i) (a i)) →
      (∀ t, (∀ i ∈ T, G i (t i)) → (∀ i, i ∉ T → t i = s i) → WPlan (FMove R) H t m) →
      WPlan (FMove R) H s (∑ i ∈ T, a i + m) := by
  induction T using Finset.induction_on with
  | empty =>
    intro s _ f
    simpa using f s (by simp) (by simp)
  | insert j T hj ih =>
    intro s p f
    rw [Finset.sum_insert hj, add_assoc]
    refine run_one j (p j (Finset.mem_insert_self ..)) s rfl fun u hu => ih _ ?_ ?_
    · intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      exact p i (Finset.mem_insert_of_mem hi)
    · intro t h1 h2
      refine f t ?_ ?_
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h2 i hj, Function.update_self]; exact hu
        · exact h1 i hi
      · intro i hi
        rw [Finset.mem_insert, not_or] at hi
        rw [h2 i hi.2, Function.update_of_ne hi.1]

def Floor {S : Type} (R : S → ℕ → (S → Prop) → Prop) (G : S → Prop) (s : S) (a : ℕ) :=
  ∀ k, WPlan R G s k → a ≤ k

theorem descend {S : Type} {R : S → ℕ → (S → Prop) → Prop} {G : S → Prop} {s U k a}
    (r : R s k U) (ne : ∃ u, U u) (lo : Floor R G s a) : ∃ u, U u ∧ Floor R G u (a - k) := by
  by_contra bad
  push Not at bad
  have all : ∀ u, U u → a - k ≠ 0 ∧ WPlan R G u (a - k - 1) := by
    intro u hu
    have := bad u hu
    simp only [Floor] at this
    push Not at this
    obtain ⟨j, p, l⟩ := this
    exact ⟨by omega, p.mono (by omega)⟩
  obtain ⟨u, hu⟩ := ne
  have h0 := (all u hu).1
  have := lo _ (.step r (fun u hu => (all u hu).2) le_rfl)
  omega

theorem family_lower (live : ∀ i s k U, R i s k U → ∃ u, U u) (F : Set (Finset ι)) {s n}
    (p : WPlan (FMove R) (fun s => ∃ T ∈ F, ∀ i ∈ T, G i (s i)) s n) :
    ∀ a : ι → ℕ, (∀ i, Floor (R i) (G i) (s i) (a i)) → ∃ T ∈ F, ∑ i ∈ T, a i ≤ n := by
  induction p with
  | done g =>
    intro a lo
    obtain ⟨T, hT, h⟩ := g
    refine ⟨T, hT, ?_⟩
    rw [Finset.sum_eq_zero fun i hi => Nat.le_zero.1 (lo i 0 (.done (h i hi)))]
    exact Nat.zero_le _
  | @step s W k n m r _ l ih =>
    intro a lo
    obtain ⟨i, U, r, rfl⟩ := r
    obtain ⟨u, hu, lu⟩ := descend r (live _ _ _ _ r) (lo i)
    obtain ⟨T, hT, h⟩ := ih _ ⟨u, hu, rfl⟩ (Function.update a i (a i - k)) (by
      intro j
      by_cases e : j = i
      · subst e; simpa using lu
      · simpa [Function.update_of_ne e] using lo j)
    refine ⟨T, hT, ?_⟩
    have : ∑ j ∈ T, a j ≤ ∑ j ∈ T, Function.update a i (a i - k) j + k := by
      by_cases hi : i ∈ T
      · rw [← Finset.add_sum_erase T a hi, ← Finset.add_sum_erase T _ hi, Function.update_self,
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
        omega
      · have : ∑ j ∈ T, Function.update a i (a i - k) j = ∑ j ∈ T, a j :=
          Finset.sum_congr rfl fun j hj =>
            Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) (a i - k) a
        omega
    omega

/-- Abstract form: only the cheapest admissible set of cases matters. -/
theorem family_plan (live : ∀ i s k U, R i s k U → ∃ u, U u) (F : Set (Finset ι)) (s n) :
    WPlan (FMove R) (fun s => ∃ T ∈ F, ∀ i ∈ T, G i (s i)) s n ↔
      ∃ T ∈ F, ∃ a : ι → ℕ, (∀ i ∈ T, WPlan (R i) (G i) (s i) (a i)) ∧ ∑ i ∈ T, a i ≤ n := by
  classical
  constructor
  · intro p
    let a : ι → ℕ := fun i => if h : ∃ k, WPlan (R i) (G i) (s i) k then Nat.find h else n + 1
    obtain ⟨T, hT, h⟩ := family_lower live F p a (by
      intro i k q
      have h : ∃ k, WPlan (R i) (G i) (s i) k := ⟨k, q⟩
      simp only [a, dite_eq_left h]
      exact Nat.find_min' h q)
    refine ⟨T, hT, a, fun i hi => ?_, h⟩
    have l : a i ≤ n := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans h
    by_cases e : ∃ k, WPlan (R i) (G i) (s i) k
    · simp only [a, dite_eq_left e]; exact Nat.find_spec e
    · simp only [a, dite_eq_right e] at l; omega
  · rintro ⟨T, hT, a, p, l⟩
    exact (run_all a 0 T s p fun t h _ => .done ⟨T, hT, h⟩).mono (by simpa using l)
end Family

section FamilyConcrete
variable {ι : Type} [DecidableEq ι] {X Q O D : ι → Type} {Z : Type}

def box (A : ∀ i, X i → Prop) (x : ∀ i, X i) : Prop := ∀ i, A i (x i)

/-- A joint query names one case and a query for it; its report concerns that case only. -/
def famRel (r : ∀ i, Q i → X i → O i → Prop) (q : Σ i, Q i) (x : ∀ i, X i) (o : Σ i, O i) : Prop :=
  ∃ o', o = ⟨q.1, o'⟩ ∧ r q.1 q.2 (x q.1) o'

variable {r : ∀ i, Q i → X i → O i → Prop} {ok : ∀ i, X i → D i → Prop} {c : ∀ i, Q i → ℕ}

omit [DecidableEq ι] in
theorem box_ne {A : ∀ i, X i → Prop} (a : ∀ i, ∃ x, A i x) : ∃ x, box A x := by
  choose x hx using a; exact ⟨x, hx⟩

theorem box_through {A : ∀ i, X i → Prop} (a : ∀ i, ∃ x, A i x) (i) {x : X i} (hx : A i x) :
    ∃ z, box A z ∧ z i = x := by
  choose y hy using a
  refine ⟨Function.update y i x, fun j => ?_, Function.update_self ..⟩
  by_cases e : j = i
  · subst e; simpa using hx
  · simpa [Function.update_of_ne e] using hy j

theorem cell_box (A : ∀ i, X i → Prop) (i : ι) (q : Q i) (o : O i) :
    cell (box A) (famRel r ⟨i, q⟩) ⟨i, o⟩ =
      box (Function.update A i (cell (A i) (r i q) o)) := by
  funext z
  simp only [cell, box, famRel, eq_iff_iff]
  constructor
  · rintro ⟨h, o', e, ho⟩ j
    cases e
    by_cases e : j = i
    · subst e; simpa using ⟨h j, ho⟩
    · simpa [Function.update_of_ne e] using h j
  · intro h
    have hi := h i
    rw [Function.update_self] at hi
    refine ⟨fun j => ?_, o, rfl, hi.2⟩
    by_cases e : j = i
    · subst e; exact hi.1
    · simpa [Function.update_of_ne e] using h j

theorem fam_sim {H : ((∀ i, X i) → Prop) → Prop} {K : (∀ i, X i → Prop) → Prop}
    (HK : ∀ A : ∀ i, X i → Prop, (∀ i, ∃ x, A i x) → (H (box A) ↔ K A))
    {A : ∀ i, X i → Prop} (a : ∀ i, ∃ x, A i x) (n : ℕ) :
    WPlan (wmoves (famRel r) (fun q => c q.1 q.2)) H (box A) n ↔
      WPlan (FMove fun i => wmoves (r i) (c i)) K A n := by
  have upd : ∀ {A : ∀ i, X i → Prop} (_ : ∀ i, ∃ x, A i x) (i) (C : X i → Prop), (∃ x, C x) →
      ∀ j, ∃ x, Function.update A i C j x := by
    intro A a i C hC j
    by_cases e : j = i
    · subst e; simpa using hC
    · simpa [Function.update_of_ne e] using a j
  constructor
  · intro p
    generalize hC : box A = C at p
    induction p generalizing A with
    | done g => subst hC; exact .done ((HK A a).1 g)
    | step m _ l ih =>
      subst hC
      obtain ⟨⟨i, q⟩, rfl, _, cov, rfl⟩ := m
      refine .step ⟨i, _, ⟨q, rfl, a i, fun x hx => ?_, rfl⟩, rfl⟩ ?_ l
      · obtain ⟨z, hz, rfl⟩ := box_through a i hx
        obtain ⟨_, o, _, ho⟩ := cov z hz
        exact ⟨o, ho⟩
      · rintro _ ⟨_, ⟨o, rfl, x, hx⟩, rfl⟩
        have a' := upd a i _ ⟨x, hx⟩
        refine ih _ ⟨⟨i, o⟩, rfl, ?_⟩ a' (cell_box ..).symm
        rw [cell_box]; exact box_ne a'
  · intro p
    induction p with
    | done g => exact .done ((HK _ a).2 g)
    | @step A _ _ _ _ m _ l ih =>
      obtain ⟨i, _, ⟨q, rfl, _, cov, rfl⟩, rfl⟩ := m
      refine .step ⟨⟨i, q⟩, rfl, box_ne a, fun z hz => ?_, rfl⟩ ?_ l
      · obtain ⟨o, ho⟩ := cov _ (hz i)
        exact ⟨⟨i, o⟩, o, rfl, ho⟩
      · rintro _ ⟨o, rfl, z, hz, o', rfl, ho⟩
        rw [cell_box]
        have ne : ∃ x, cell (A i) (r i q) o' x := ⟨z i, hz i, ho⟩
        exact ih _ ⟨_, ⟨o', rfl, ne⟩, rfl⟩ (upd a i _ ne)

/-- **Main extension.** Any family of nonempty cases, positive prices, and any joint goal which on
boxes amounts to settling all cases of some member of `F`: adaptivity across cases saves nothing. -/
theorem family (pos : ∀ i q, 0 < c i q) (F : Set (Finset ι)) {okJ : (∀ i, X i) → Z → Prop}
    (goal : ∀ A : ∀ i, X i → Prop, (∀ i, ∃ x, A i x) →
      (Goal okJ (box A) ↔ ∃ T ∈ F, ∀ i ∈ T, Goal (ok i) (A i)))
    {A : ∀ i, X i → Prop} (a : ∀ i, ∃ x, A i x) (n : ℕ) :
    Solvable (famRel r) okJ (fun q => c q.1 q.2) (box A) n ↔
      ∃ T ∈ F, ∃ b : ι → ℕ, (∀ i ∈ T, Solvable (r i) (ok i) (c i) (A i) (b i)) ∧
        ∑ i ∈ T, b i ≤ n := by
  rw [bridge (c := fun q : Σ i, Q i => c q.1 q.2) (fun q => pos q.1 q.2) (box_ne a), fam_sim goal a,
    family_plan (R := fun i => wmoves (r i) (c i)) (G := fun i => Goal (ok i))]
  · simp only [bridge (pos _) (a _)]
  · rintro i s k U ⟨q, _, ⟨x, hx⟩, cov, rfl⟩
    obtain ⟨o, ho⟩ := cov x hx
    exact ⟨_, o, rfl, x, hx, ho⟩

/-- All of finitely many cases: the price is the sum. -/
theorem all_cases [Fintype ι] (pos : ∀ i q, 0 < c i q) {A : ∀ i, X i → Prop}
    (a : ∀ i, ∃ x, A i x) (n : ℕ) :
    Solvable (famRel r) (fun x (d : ∀ i, D i) => ∀ i, ok i (x i) (d i))
        (fun q => c q.1 q.2) (box A) n ↔
      ∃ b : ι → ℕ, (∀ i, Solvable (r i) (ok i) (c i) (A i) (b i)) ∧ ∑ i, b i ≤ n := by
  rw [family (ok := ok) pos {Finset.univ} _ a]
  · simp
  · intro B b
    simp only [Set.mem_singleton_iff, exists_eq_left, Finset.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨d, h⟩ i
      refine ⟨d i, fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := box_through b i hx
      exact h z hz i
    · intro h
      choose d hd using h
      exact ⟨d, fun x hx i => hd i _ (hx i)⟩

/-- Answer what you like, abstain elsewhere; it is enough that on each run the *right* answers
cover some member of `F`, and the policy need not say which.  The price is the cheapest member. -/
theorem some_cases (pos : ∀ i q, 0 < c i q) (F : Set (Finset ι)) {A : ∀ i, X i → Prop}
    (a : ∀ i, ∃ x, A i x) (n : ℕ) :
    Solvable (famRel r)
        (fun x (z : ∀ i, Option (D i)) => ∃ T ∈ F, ∀ i ∈ T, ∃ d, z i = some d ∧ ok i (x i) d)
        (fun q => c q.1 q.2) (box A) n ↔
      ∃ T ∈ F, ∃ b : ι → ℕ, (∀ i ∈ T, Solvable (r i) (ok i) (c i) (A i) (b i)) ∧
        ∑ i ∈ T, b i ≤ n := by
  classical
  refine family pos F ?_ a n
  intro B b
  constructor
  · rintro ⟨z, h⟩
    -- one world that is wrong for every case whose answer can be wrong
    have : ∀ i, ∃ x, B i x ∧ ((∃ d, z i = some d ∧ ok i x d) → Goal (ok i) (B i)) := by
      intro i
      by_cases w : ∃ x, B i x ∧ ¬ ∃ d, z i = some d ∧ ok i x d
      · obtain ⟨x, hx, no⟩ := w; exact ⟨x, hx, fun y => (no y).elim⟩
      · push Not at w
        obtain ⟨x, hx⟩ := b i
        refine ⟨x, hx, ?_⟩
        rintro ⟨d, e, _⟩
        refine ⟨d, fun y hy => ?_⟩
        obtain ⟨d', e', g⟩ := w y hy
        rw [e] at e'; cases e'; exact g
    choose x hx hg using this
    obtain ⟨T, hT, g⟩ := h x hx
    exact ⟨T, hT, fun i hi => hg i (g i hi)⟩
  · rintro ⟨T, hT, g⟩
    refine ⟨fun i => if h : Goal (ok i) (B i) then some h.choose else none,
      fun x hx => ⟨T, hT, fun i hi => ⟨(g i hi).choose, by simp [g i hi], ?_⟩⟩⟩
    exact (g i hi).choose_spec _ (hx i)

/-- **Coupled goal.** Only the total of the answers must be right (their parity example is
`M = ZMod 2`, `f = id`).  In any commutative group the price is exactly that of learning every
summand. -/
theorem total [Fintype ι] {M : Type} [AddCommGroup M] (f : ∀ i, X i → M)
    (pos : ∀ i q, 0 < c i q) {A : ∀ i, X i → Prop} (a : ∀ i, ∃ x, A i x) (n : ℕ) :
    Solvable (famRel r) (fun x (d : ι → M) => ∑ i, d i = ∑ i, f i (x i))
        (fun q => c q.1 q.2) (box A) n ↔
      ∃ b : ι → ℕ, (∀ i, Solvable (r i) (fun x d => d = f i x) (c i) (A i) (b i)) ∧
        ∑ i, b i ≤ n := by
  rw [family (ok := fun i x d => d = f i x) pos {Finset.univ} _ a]
  · simp
  · intro B b
    simp only [Set.mem_singleton_iff, exists_eq_left, Finset.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨d, h⟩ i
      obtain ⟨y, hy⟩ := box_ne b
      refine ⟨f i (y i), fun x hx => ?_⟩
      have h2 : ∑ i, d i = ∑ j, f j (Function.update y i x j) := h (Function.update y i x) (fun j => by
        by_cases e : j = i
        · subst e; simpa using hx
        · simpa [Function.update_of_ne e] using hy j)
      have h1 : ∑ i, d i = ∑ j, f j (y j) := h y hy
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => f j (Function.update y i x j)) (Finset.mem_univ i),
        Function.update_self, Finset.sum_congr rfl fun j hj =>
          congrArg (f j) (Function.update_of_ne (Finset.ne_of_mem_erase hj) x y)] at h2
      exact add_right_cancel h2
    · intro h
      choose d hd using h
      exact ⟨d, fun x hx => Finset.sum_congr rfl fun i _ => hd i _ (hx i)⟩
end FamilyConcrete

/-- The parity example for `k` bits: every single answer is locally fine, the parity needs `k`. -/
theorem parity (k n : ℕ) :
    Solvable (famRel (fun (_ : Fin k) (_ : Unit) (x o : ZMod 2) => o = x))
      (fun x (d : Fin k → ZMod 2) => ∑ i, d i = ∑ i, x i) (fun _ => 1) (box fun _ _ => True) n ↔
      k ≤ n := by
  have bit : ∀ b, Solvable (fun (_ : Unit) (x o : ZMod 2) => o = x) (fun x d => d = x)
      (fun _ => 1) (fun _ => True) b ↔ 1 ≤ b := by
    intro b
    constructor
    · rintro ⟨pol, s⟩
      by_contra hb
      cases e : pol [] with
      | inl q => have := ((s 0 trivial [] trivial).1 q e).2; simp [spent] at this; omega
      | inr d =>
        have h0 := (s 0 trivial [] trivial).2 d e
        have h1 := (s 1 trivial [] trivial).2 d e
        rw [h0] at h1; exact absurd h1 (by decide)
    · intro hb
      refine ⟨fun h => match h with | [] => .inl () | o :: _ => .inr o, fun x _ h hr => ?_⟩
      match h, hr with
      | [], _ => exact ⟨fun q _ => ⟨⟨x, rfl⟩, by simpa [spent] using hb⟩, fun d e => by simp at e⟩
      | [o], ⟨_, q, _, ho⟩ =>
        exact ⟨fun q e => by simp at e, fun d e => by simp at e; rw [← e]; exact ho⟩
      | _ :: _ :: _, ⟨⟨_, _⟩, q, e, _⟩ => simp at e
  refine (total (r := fun (_ : Fin k) (_ : Unit) (x o : ZMod 2) => o = x) (c := fun _ _ => 1)
    (A := fun _ _ => True) (fun _ x => x) (fun _ _ => Nat.one_pos) (fun _ => ⟨0, trivial⟩) n).trans ?_
  simp only [bit]
  constructor
  · rintro ⟨b, h, l⟩
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h i
      _ ≤ n := l
  · intro h; exact ⟨fun _ => 1, fun _ => le_rfl, by simpa using h⟩

/-! ## 6. Ambiguity that is frozen with the hidden world costs the same -/
section Frozen
variable {X Q O D : Type} {r : Q → X → O → Prop} {ok : X → D → Prop} {c : Q → ℕ}

/-- The world fixes in advance one legal report for each query. -/
def Froz (r : Q → X → O → Prop) (A : X → Prop) (w : X × (Q → O)) : Prop :=
  A w.1 ∧ ∀ q, r q w.1 (w.2 q)

theorem frozen (pos : ∀ q, 0 < c q) (total : ∀ q x, ∃ o, r q x o) {A : X → Prop}
    (ne : ∃ x, A x) (n : ℕ) :
    Solvable (fun q (w : X × (Q → O)) o => o = w.2 q) (fun w d => ok w.1 d) c (Froz r A) n ↔
      Solvable r ok c A n := by
  classical
  constructor
  · have ne' : ∃ w, Froz r A w := by
      obtain ⟨x, hx⟩ := ne
      choose f hf using fun q => total q x
      exact ⟨(x, f), hx, hf⟩
    rw [bridge pos ne', bridge pos ne]
    -- `K` is the partial table of reports already seen
    suffices key : ∀ C n, WPlan (wmoves (fun q (w : X × (Q → O)) o => o = w.2 q) c)
        (Goal fun w d => ok w.1 d) C n → ∀ K : Q → Option O,
        C = (fun w => Froz r A w ∧ ∀ q o, K q = some o → w.2 q = o) →
        (∃ x, A x ∧ ∀ q o, K q = some o → r q x o) →
        WPlan (wmoves r c) (Goal ok) (fun x => A x ∧ ∀ q o, K q = some o → r q x o) n by
      intro p
      have := key _ _ p (fun _ => none) (by simp) (by simpa using ne)
      simpa using this
    intro C n p
    induction p with
    | done g =>
      rintro K rfl _
      obtain ⟨d, h⟩ := g
      refine .done ⟨d, fun x hx => ?_⟩
      choose f hf using fun q => total q x
      refine h (x, fun q => (K q).getD (f q)) ⟨⟨hx.1, fun q => ?_⟩, fun q o e => by simp [e]⟩
      cases e : K q with
      | none => simpa [e] using hf q
      | some o => simpa [e] using hx.2 q o e
    | @step C U k n m a _ l ih =>
      rintro K rfl neK
      obtain ⟨q, rfl, ⟨w, hw⟩, _, rfl⟩ := a
      cases e : K q with
      | some o =>
        refine (ih _ ⟨o, rfl, w, hw, (hw.2 q o e).symm⟩ K ?_ neK).mono (by omega)
        funext v
        simp only [cell, eq_iff_iff, and_iff_left_iff_imp]
        exact fun h => (h.2 q o e).symm
      | none =>
        refine .step ⟨q, rfl, neK, fun x _ => total q x, rfl⟩ ?_ l
        rintro _ ⟨o, rfl, x, hx⟩
        have E : cell (fun x => A x ∧ ∀ q o, K q = some o → r q x o) (r q) o =
            fun x => A x ∧ ∀ q' o', Function.update K q (some o) q' = some o' → r q' x o' := by
          funext y
          simp only [cell, eq_iff_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun q' o' => ?_⟩
            by_cases eq : q' = q
            · subst eq; simp only [Function.update_self, Option.some.injEq]; rintro rfl; exact h3
            · rw [Function.update_of_ne eq]; exact h2 q' o'
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, fun q' o' e' => h2 q' o' ?_⟩, h2 q o (by simp)⟩
            rw [Function.update_of_ne (by rintro rfl; rw [e] at e'; cases e')]; exact e'
        rw [E] at hx ⊢
        choose f hf using fun q => total q x
        refine ih _ ⟨o, rfl, (x, fun q' => (Function.update K q (some o) q').getD (f q')), ?_⟩ _ ?_ ⟨x, hx⟩
        · refine ⟨⟨⟨hx.1, fun q' => ?_⟩, fun q' o' e' => ?_⟩, by simp⟩
          · cases e' : Function.update K q (some o) q' with
            | none => simpa [e'] using hf q'
            | some o' => simpa [e'] using hx.2 q' o' e'
          · have : q' ≠ q := by rintro rfl; rw [e] at e'; cases e'
            simp [Function.update_of_ne this, e']
        · funext v
          simp only [cell, eq_iff_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun q' o' => ?_⟩
            by_cases eq : q' = q
            · subst eq; simp only [Function.update_self, Option.some.injEq]; rintro rfl; exact h3.symm
            · rw [Function.update_of_ne eq]; exact h2 q' o'
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, fun q' o' e' => h2 q' o' ?_⟩, (h2 q o (by simp)).symm⟩
            rw [Function.update_of_ne (by rintro rfl; rw [e] at e'; cases e')]; exact e'
  · rintro ⟨pol, s⟩
    refine ⟨pol, fun w hw h hr => ?_⟩
    have : ∀ h, Run (fun q (w : X × (Q → O)) o => o = w.2 q) pol w h → Run r pol w.1 h := by
      intro h
      induction h with
      | nil => exact id
      | cons o h ih => rintro ⟨a, q, e, rfl⟩; exact ⟨ih a, q, e, hw.2 q⟩
    have := s w.1 hw.1 h (this h hr)
    exact ⟨fun q e => ⟨⟨_, rfl⟩, (this.1 q e).2⟩, this.2⟩
end Frozen

#print axioms ends
#print axioms family
#print axioms all_cases
#print axioms some_cases
#print axioms total
#print axioms parity
#print axioms frozen
#print axioms bridge
#print axioms joint_policies
#print axioms empty_gap
end XP
