import Cascade.Org
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# What the matcher found, and what it could not tell

Calibration copy, not corpus material.  Rebuilt from the prose account of the matcher trials; no script or list of
matches survives.  Declaration names are new.

* **The one cross-module composite it found.**  `eq_of_childless` and `atomic_unique` are the two lemmas, and
  `same_start` their composite.  Both conditions are needed: `shared_label` drops disjoint labels and
  `shared_descendant` drops that the starts have no children.
* **A shape match in both directions that is not a common theorem.**  `first` and `xor` do not factor through each
  other, by one argument with two inputs (`not_factor`), and together they decide the second bit (`together`).
* **A composite that is true for no reason.**  Three hypotheses give a lower bound of two readings, and any other
  (`any_bound`), because no case satisfies them (`unsatisfiable`).  Leaving out any one makes the bound false
  (`without_settlement`, `without_constancy`, `without_conflict`), so testing the hypotheses one at a time finds each of
  them needed.
* **An inclusion for want of members.**  Readings accepted by two sources lie within the wider ones, whether or not any
  is accepted (`accepted_within`).  That some reading is accepted adds the distance bound (`accepted_iff`).
-/

set_option autoImplicit false

namespace Calibration.Matcher
open Cascade Cascade.FinHigraph

/-! ## The composite across two modules -/

theorem eq_of_childless {n : ℕ} {H : FinHigraph n} {x y : Fin n} (hx : H.sub x = []) (h : H.SubStar x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, -⟩
  · rfl
  · have hz : z ∈ H.sub x := hz
    rw [hx] at hz
    cases hz

theorem atomic_unique {O : Org} (w : O.wellFormed = true) {x y : Fin O.n} {b : ℕ} (hx : O.H.sub x = [])
    (hy : O.H.sub y = []) (hb : b ∈ O.μ x) (hb' : b ∈ O.μ y) : x = y :=
  by_contra fun h => O.atomic_disjoint w h hx hy hb hb'

theorem same_start {O : Org} (w : O.wellFormed = true) {x x' y y' : Fin O.n} {b : ℕ} (hx : O.H.sub x = [])
    (hx' : O.H.sub x' = []) (h : O.H.SubStar x y) (h' : O.H.SubStar x' y') (hb : b ∈ O.μ y) (hb' : b ∈ O.μ y') :
    x = x' := by
  obtain rfl := eq_of_childless hx h
  obtain rfl := eq_of_childless hx' h'
  exact atomic_unique w hx hx' hb hb'

/-- Two blobs without children bear one label.  Only the clause of disjoint labels fails. -/
theorem shared_label : let O : Org := ⟨2, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => [0]⟩
    O.wellFormed = false ∧ O.H.acyclicCheck = true ∧ O.H.disjointSource = true ∧
      O.H.sub 0 = [] ∧ O.H.sub 1 = [] ∧ 0 ∈ O.μ 0 ∧ 0 ∈ O.μ 1 := by
  decide +kernel

/-- Two parents of one blob: well formed, and walks from different starts end at one label. -/
theorem shared_descendant : ∃ O : Org, O.wellFormed = true ∧ ∃ x x' y : Fin O.n, x ≠ x' ∧
    O.H.SubStar x y ∧ O.H.SubStar x' y ∧ 0 ∈ O.μ y :=
  ⟨⟨3, ⟨fun x => if x = 2 then [] else [2], fun _ _ => 0, []⟩, fun x => if x = 2 then [0] else []⟩, by decide +kernel,
    (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), by decide, .single (show (2 : Fin 3) ∈ _ by decide),
    .single (show (2 : Fin 3) ∈ _ by decide), show 0 ∈ _ by decide⟩

/-! ## One argument, two observations -/

theorem not_factor {X A B : Type} (f : X → A) (g : X → B) {x x' : X} (hf : f x = f x') (hg : g x ≠ g x') :
    ¬ ∃ d : A → B, ∀ x, g x = d (f x) :=
  fun ⟨d, h⟩ => hg (by rw [h, h, hf])

theorem first_xor : (¬ ∃ d : Bool → Bool, ∀ p : Bool × Bool, (p.1 ^^ p.2) = d p.1) ∧
    ¬ ∃ d : Bool → Bool, ∀ p : Bool × Bool, p.1 = d (p.1 ^^ p.2) :=
  ⟨not_factor (fun p : Bool × Bool => p.1) (fun p => p.1 ^^ p.2) (x := (false, false)) (x' := (false, true)) rfl
      (by decide),
    not_factor (fun p : Bool × Bool => p.1 ^^ p.2) (fun p => p.1) (x := (false, false)) (x' := (true, true)) rfl
      (by decide)⟩

theorem together (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

/-! ## A lower bound from hypotheses that cannot hold together -/

/-- Tests chosen by earlier answers, then an answer. -/
inductive Plan (E Y A : Type) where
  | done (a : A)
  | ask (e : E) (k : Y → Plan E Y A)

namespace Plan
variable {X E Y A : Type} (t : E → X → Y)

def run : Plan E Y A → X → A
  | done a, _ => a
  | ask e k, x => (k (t e x)).run x

def cost : Plan E Y A → X → ℕ
  | done _, _ => 0
  | ask e k, x => (k (t e x)).cost x + 1

end Plan

variable {X E Y A : Type}

/-- Some plan gives an acceptable answer in every case, with at most `n` tests. -/
def SettledWithin (t : E → X → Y) (acc : X → A → Prop) (n : ℕ) : Prop :=
  ∃ p : Plan E Y A, ∀ x, acc x (p.run t x) ∧ p.cost t x ≤ n

/-- The allowed tests are constant. -/
def Constant (t : E → X → Y) : Prop := ∀ e x x', t e x = t e x'

/-- Two cases have no acceptable answer in common. -/
def Conflict (acc : X → A → Prop) : Prop := ∃ x x', ∀ a, ¬ (acc x a ∧ acc x' a)

theorem run_eq {t : E → X → Y} (h : Constant t) (p : Plan E Y A) (x x' : X) : p.run t x = p.run t x' := by
  induction p with
  | done => rfl
  | ask e k ih => simp only [Plan.run]; rw [h e x x']; exact ih _

theorem unsatisfiable (t : E → X → Y) (acc : X → A → Prop) (n : ℕ) :
    ¬ (SettledWithin t acc n ∧ Constant t ∧ Conflict acc) := by
  rintro ⟨⟨p, hp⟩, hc, x, x', h⟩
  exact h _ ⟨(hp x).1, run_eq hc p x x' ▸ (hp x').1⟩

theorem any_bound (t : E → X → Y) (acc : X → A → Prop) (n m : ℕ) (h1 : SettledWithin t acc n) (h2 : Constant t)
    (h3 : Conflict acc) : m ≤ n :=
  (unsatisfiable t acc n ⟨h1, h2, h3⟩).elim

theorem without_settlement : ∃ (t : Unit → Bool → Unit) (acc : Bool → Bool → Prop), Constant t ∧ Conflict acc ∧
    ¬ 2 ≤ 0 :=
  ⟨fun _ _ => (), fun x a => a = x, fun _ _ _ => rfl, ⟨false, true, by rintro a ⟨rfl, h⟩; cases h⟩, by decide⟩

theorem without_constancy : ∃ (t : Unit → Bool → Bool) (acc : Bool → Bool → Prop), SettledWithin t acc 1 ∧
    Conflict acc ∧ ¬ 2 ≤ 1 :=
  ⟨fun _ x => x, fun x a => a = x, ⟨.ask () .done, fun _ => ⟨rfl, le_rfl⟩⟩,
    ⟨false, true, by rintro a ⟨rfl, h⟩; cases h⟩, by decide⟩

theorem without_conflict : ∃ (t : Unit → Bool → Unit) (acc : Bool → Bool → Prop), SettledWithin t acc 0 ∧
    Constant t ∧ ¬ 2 ≤ 0 :=
  ⟨fun _ _ => (), fun _ _ => True, ⟨.done true, fun _ => ⟨trivial, le_rfl⟩⟩, fun _ _ _ => rfl, by decide⟩

/-- With at most one case the third hypothesis is what fails, unless no answer is acceptable. -/
theorem conflict_of_subsingleton [Subsingleton X] {acc : X → A → Prop} (h : Conflict acc) : ∃ x, ∀ a, ¬ acc x a := by
  obtain ⟨x, x', h⟩ := h
  exact ⟨x, fun a ha => h a ⟨ha, Subsingleton.elim x x' ▸ ha⟩⟩

/-! ## Accepted readings -/

theorem accepted_within (c c' ε δ : ℝ) (h : ε ≤ δ) :
    Set.Icc (c - ε) (c + ε) ∩ Set.Icc (c' - ε) (c' + ε) ⊆ Set.Icc (c - δ) (c + δ) :=
  fun _ hx => ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩

theorem accepted_iff (c c' ε : ℝ) :
    (Set.Icc (c - ε) (c + ε) ∩ Set.Icc (c' - ε) (c' + ε)).Nonempty ↔ |c - c'| ≤ 2 * ε := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact ⟨(c + c') / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

#print axioms same_start
#print axioms shared_label
#print axioms shared_descendant
#print axioms first_xor
#print axioms unsatisfiable
#print axioms without_settlement
#print axioms without_constancy
#print axioms without_conflict
#print axioms accepted_iff

end Calibration.Matcher
