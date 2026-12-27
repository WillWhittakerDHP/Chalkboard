import Settling
import Disturbing
/-!
# A prediction of the earlier plan, and a limit of it

The plan predicted that settling while access changes is settling by tests that change their subject, the subject being
the case together with its access state, where a forbidden test reads "nothing" and changes nothing.  It holds.
-/
set_option autoImplicit false
namespace B4
open Cascade.Settling Cascade.Settling.Remedies Inquiry.Resolution Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests (BoundedDisturbance.Tree)

variable {X Y ι O Q E S : Type}

/-- The answer that a performance ends with. -/
def answer (M : Model S E O) : BoundedDisturbance.Tree E O Y → S → Y
  | .done y, _ => y
  | .ask e k, s => answer M (k (M.read e s)) (M.effect e s)

open Classical in
/-- Cases with an access state, as the subject of tests that may change it. -/
noncomputable def accessModel (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) : Model (X × Q) ι (Option O) where
  read i s := if i ∈ acc s.2 then some (t i s.1) else none
  effect i s := if i ∈ acc s.2 then (s.1, next s.2 i (t i s.1)) else s

theorem from_iff_disturbing [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q}
    {q : Q} {n : ℕ} {Γ : Set X} : SettleableFrom R t acc next q n Γ ↔ ∃ τ : BoundedDisturbance.Tree ι (Option O) Y,
      τ.Within Set.univ n ∧ ∀ x ∈ Γ, R x (answer (accessModel t acc next) τ (x, q)) := by
  constructor
  · intro h
    induction n generalizing q Γ with
    | zero => exact (from_zero.1 h).imp' .done fun y hy => ⟨trivial, hy⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ | ⟨i, hi, h⟩ := from_succ.1 h
      · exact ⟨.done y, trivial, hy⟩
      choose k hw hk using fun o => ih (h o)
      refine ⟨.ask i fun o => o.elim (.done (Classical.arbitrary Y)) k, ⟨trivial, ?_⟩, fun x hx => ?_⟩
      · rintro (_ | o)
        exacts [by cases n <;> trivial, hw o]
      · simpa [answer, accessModel, hi] using hk _ x ⟨hx, rfl⟩
  · rintro ⟨τ, hw, h⟩
    induction τ generalizing q n Γ with
    | done y => exact from_of_mem ⟨y, h⟩
    | ask i k ih =>
      obtain _ | n := n
      · exact hw.elim
      by_cases hi : i ∈ acc q
      · refine from_succ.2 (.inr ⟨i, hi, fun o => ih _ (hw.2 (some o)) ?_⟩)
        rintro x ⟨hx, rfl⟩
        simpa [answer, accessModel, hi] using h x hx
      · refine from_mono subset_rfl (fun _ => subset_rfl) (Nat.le_succ n) subset_rfl (ih none (hw.2 none) fun x hx => ?_)
        simpa [answer, accessModel, hi] using h x hx

/-! ## Tests with several possible outcomes

`T e x` holds the possible readings with the states they leave. -/

/-- The records and last states that performing a strategy can produce. -/
def Outcome (T : E → X → Set (O × X)) : Tree E O → X → List O → X → Prop
  | .done _, x, l, z => l = [] ∧ z = x
  | .ask e k, x, l, z => ∃ o y l', (o, y) ∈ T e x ∧ l = o :: l' ∧ Outcome T (k o) y l' z

/-- Whatever happens, the record settles `f` for the state at the end. -/
def SettlesNow {A : Type} (T : E → X → Set (O × X)) (f : X → A) (t : Tree E O) : Prop :=
  ∀ x y l z z', Outcome T t x l z → Outcome T t y l z' → f z = f z'

namespace Chance

/-- A side and a place `0, 1, 2`.  `spin` goes from `0` to `1` or `2` and reads which; `look i` reads the side at `i`;
every other test at `1` or `2` goes back to `0`.  No test changes the side. -/
inductive Test | spin | look (i : Fin 3)

open Classical in
def T : Test → Bool × Fin 3 → Set (Fin 3 × (Bool × Fin 3))
  | .spin, (b, p) => if p = 0 then {(1, (b, 1)), (2, (b, 2))} else {(0, (b, 0))}
  | .look i, (b, p) => if p = 0 then {(0, (b, 0))} else if p = i then {(if b then 1 else 2, (b, p))} else {(0, (b, 0))}

/-- Go to a known place, and look there. -/
def plan : Tree Test (Fin 3) :=
  .ask .spin fun o => if o = 0 then .ask .spin fun o => .ask (.look o) fun _ => .done () else .ask (.look o) fun _ => .done ()

theorem plan_settles : SettlesNow T Prod.fst plan := by
  have h0 (b : Bool) : T .spin (b, 0) = {(1, (b, 1)), (2, (b, 2))} := by simp [T]
  have h1 (b : Bool) : T .spin (b, 1) = {(0, (b, 0))} := by simp [T]
  have h2 (b : Bool) : T .spin (b, 2) = {(0, (b, 0))} := by simp [T]
  have k1 (b : Bool) : T (.look 1) (b, 1) = {(if b then 1 else 2, (b, 1))} := by simp [T]
  have k2 (b : Bool) : T (.look 2) (b, 2) = {(if b then 1 else 2, (b, 2))} := by simp [T]
  have key (b : Bool) (p : Fin 3) (l : List (Fin 3)) (z : Bool × Fin 3) (h : Outcome T plan (b, p) l z) :
      z.1 = b ∧ l.getLast? = some (if b then 1 else 2) := by
    have fin3 := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
    unfold plan Outcome at h
    obtain ⟨o, y, l', ho, rfl, h⟩ := h
    rcases fin3 with rfl | rfl | rfl
    · rw [h0] at ho
      obtain ho | ho := ho <;> cases ho <;>
        simp only [Outcome, k1, k2, Fin.isValue, one_ne_zero, Fin.reduceEq, ite_false, Set.mem_singleton_iff] at h <;>
        obtain ⟨_, _, _, ho, rfl, rfl, rfl⟩ := h <;> cases ho <;> exact ⟨rfl, rfl⟩
    all_goals
      first | rw [h1] at ho | rw [h2] at ho
      cases ho
      simp only [Outcome, ite_true, h0] at h
      obtain ⟨o, y, l', ho, rfl, o', y', l'', ho', rfl, rfl, rfl⟩ := h
      obtain ho | ho := ho <;> cases ho <;> first | rw [k1] at ho' | rw [k2] at ho'
      all_goals cases ho'; exact ⟨rfl, rfl⟩
  rintro ⟨b, p⟩ ⟨b', p'⟩ l z z' h h'
  obtain ⟨h1, h2⟩ := key b p l z h
  obtain ⟨h1', h2'⟩ := key b' p' l z' h'
  rw [h1, h1']
  cases b <;> cases b' <;> simp_all

/-- After any list, both sides can have given one record and be together at a place where the next test may miss. -/
theorem list_fails (w : List Test) : ¬ SettlesNow T Prod.fst (preset w) := by
  have key : ∀ w : List Test, (∃ l, ∀ b, ∃ q, Outcome T (preset w) (b, 0) l (b, q)) ∧
      ∃ p, p ≠ 0 ∧ ∃ l, ∀ b, ∃ q, Outcome T (preset w) (b, p) l (b, q) := by
    intro w
    induction w with
    | nil => exact ⟨⟨[], fun b => ⟨0, rfl, rfl⟩⟩, 1, by decide, [], fun b => ⟨1, rfl, rfl⟩⟩
    | cons e w ih =>
      obtain ⟨⟨l, hl⟩, p, hp, l', hl'⟩ := ih
      have fin3 := (by decide : ∀ p : Fin 3, p ≠ 0 → p = 1 ∨ p = 2) p hp
      constructor
      · cases e with
        | spin => exact ⟨p :: l', fun b => (hl' b).imp fun q h => ⟨p, _, _, by
            rcases fin3 with rfl | rfl <;> simp [T], rfl, h⟩⟩
        | look i => exact ⟨0 :: l, fun b => (hl b).imp fun q h => ⟨0, _, _, by simp [T], rfl, h⟩⟩
      · cases e with
        | spin => exact ⟨1, by decide, 0 :: l, fun b => (hl b).imp fun q h => ⟨0, _, _, by simp [T], rfl, h⟩⟩
        | look i =>
          obtain ⟨p, hp, hi⟩ : ∃ p : Fin 3, p ≠ 0 ∧ p ≠ i := by revert i; decide
          exact ⟨p, hp, 0 :: l, fun b => (hl b).imp fun q h => ⟨0, _, _, by simp [T, hp, hi], rfl, h⟩⟩
  intro h
  obtain ⟨⟨l, hl⟩, -⟩ := key w
  obtain ⟨q, hq⟩ := hl true
  obtain ⟨q', hq'⟩ := hl false
  exact absurd (h _ _ _ _ _ hq hq') (by simp)
end Chance

/-- **Chance brings back the need to choose.** Finitely many states, a question that no test disturbs, readings that
show what happened: a strategy settles it, and no fixed list does.  For exact tests this cannot happen
(`settlesPresent_tfae`). -/
theorem chance_needs_choice : ∃ (X E O : Type) (_ : Finite X) (T : E → X → Set (O × X)) (f : X → Bool),
    (∀ e x, ∀ a ∈ T e x, f a.2 = f x) ∧ (∀ e x, ∀ a ∈ T e x, ∀ b ∈ T e x, a.1 = b.1 → a = b) ∧
      (∃ t, SettlesNow T f t) ∧ ∀ w : List E, ¬ SettlesNow T f (preset w) := by
  refine ⟨Bool × Fin 3, Chance.Test, Fin 3, inferInstance, Chance.T, Prod.fst, ?_, ?_, ⟨_, Chance.plan_settles⟩,
    Chance.list_fails⟩
  · rintro (_ | i) ⟨b, p⟩ a ha <;> simp only [Chance.T] at ha <;> split_ifs at ha <;> aesop
  · rintro (_ | i) ⟨b, p⟩ a ha c hc hac <;> simp only [Chance.T] at ha hc <;> split_ifs at ha hc <;> aesop

/-- **Undecided here**: whether the fourth power in `exists_lasting_list` can be a cube when tests give readings, as it
can when they give none (`exists_reset_class`). -/
def Blocker : Prop := ∃ c : ℕ, ∀ (X E Y A : Type) [Finite X] (M : Model X E Y) (f : X → A),
  (∃ t, M.SettlesPresent Set.univ (lasting M.effect (partIssue f)) t) →
    ∃ w : List E, w.length ≤ c * Nat.card X ^ 3 ∧
      M.SettlesPresent Set.univ (lasting M.effect (partIssue f)) (preset w)
end B4
#print axioms B4.from_iff_disturbing
#print axioms B4.chance_needs_choice
