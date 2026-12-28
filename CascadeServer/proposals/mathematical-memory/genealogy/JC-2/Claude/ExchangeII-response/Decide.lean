import Durable
import E1
/-! Codex's durable-record criterion made finite and executable. -/
set_option autoImplicit false
namespace Decide
open Trial Trial.Durable
variable {X Y E : Type} (A : X → Y → Prop) (d : E → X → X)

theorem run_eq (w : List E) (x : X) : E1.run (fun e x => d e x) w x = walk d w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih _

/-- Two worlds share an answer after every word iff they do after every word of length at most `C(n,2) - 1`. -/
theorem edge_iff_short [Fintype X] (t : Total A) (x y : X) :
    Edge A d x y ↔ ∀ w : List E, w.length ≤ (Fintype.card X).choose 2 - 1 → ∃ a, A (walk d w x) a ∧ A (walk d w y) a := by
  refine ⟨fun h w _ => h w, fun h w => ?_⟩
  have := E1.dynCompat_of_choose (step := fun e x => d e x) (A := fun x => {a | A x a}) t (x := x) (y := y)
    (fun s hs => by rw [run_eq, run_eq]; exact h s hs) w
  rw [run_eq, run_eq] at this; exact this

/-- No chains of edges are needed: one answer for each world and everything joined to it directly. No finiteness. -/
theorem star (t : Total A) : (∃ R, Coarsest A d R) ↔ ∀ x, ∃ a, ∀ y, Edge A d x y → A y a := by
  rw [empty_test A d t]
  refine ⟨fun h x => (h x).imp fun a ha y e => ha y (.edge e), fun h x => ?_⟩
  -- direct joining is already transitive
  have tr : ∀ {x y z}, Edge A d x y → Edge A d y z → Edge A d x z := by
    intro x y z hxy hyz w
    obtain ⟨a, ha⟩ := h (walk d w y)
    have go {u v : X} (e : Edge A d u v) : Edge A d (walk d w u) (walk d w v) := fun v => by
      simpa [walk, List.foldl_append] using e (w ++ v)
    have sy : Edge A d y x := fun w => (hxy w).imp fun _ h => h.symm
    exact ⟨a, ha _ (go sy), ha _ (go hyz)⟩
  obtain ⟨a, ha⟩ := h x
  refine ⟨a, fun y p => ha y ?_⟩
  clear ha
  induction p with
  | edge e => exact e
  | refl x => exact fun w => (t _).imp fun _ h => ⟨h, h⟩
  | symm _ ih => exact fun w => (ih w).imp fun _ h => h.symm
  | trans _ _ ih ih' => exact tr ih ih'

/-- Words of length at most `n`, as a finite list. -/
def words [Fintype E] [DecidableEq E] : ℕ → Finset (List E)
  | 0 => {[]}
  | n + 1 => insert [] ((Finset.univ ×ˢ words n).image fun p => p.1 :: p.2)
theorem mem_words [Fintype E] [DecidableEq E] : ∀ (n : ℕ) (w : List E), w ∈ words n ↔ w.length ≤ n
  | 0, w => by simp [words]
  | n + 1, [] => by simp [words]
  | n + 1, e :: w => by simp [words, mem_words n w]

theorem finite_test [Fintype X] [Fintype E] [DecidableEq E] (t : Total A) : (∃ R, Coarsest A d R) ↔
    ∀ x, ∃ a, ∀ y, (∀ w ∈ words (E := E) ((Fintype.card X).choose 2 - 1), ∃ a, A (walk d w x) a ∧ A (walk d w y) a) → A y a := by
  rw [star A d t]
  simp only [mem_words, ← edge_iff_short A d t]

/-- Codex's question, answered by computation. -/
def decideCoarsest [Fintype X] [Fintype Y] [Fintype E] [DecidableEq E] [∀ x y, Decidable (A x y)] (t : Total A) :
    Decidable (∃ R, Coarsest A d R) := decidable_of_iff _ (finite_test A d t).symm

/-! Codex's example: three worlds, one swap. -/
def al : Fin 3 → Bool → Prop := fun x b => (x = 0 → b = false) ∧ (x = 2 → b = true)
instance : ∀ x b, Decidable (al x b) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
def sw : Unit → Fin 3 → Fin 3 := fun _ => ![1, 0, 2]
theorem tot : Total al := by unfold Total al; decide
theorem example_dynamic : ∃ R, Coarsest al sw R := (finite_test al sw tot).2 (by decide)
theorem example_static : ¬ ∃ R, Coarsest al (idle : Empty → Fin 3 → Fin 3) R := fun h => absurd ((finite_test al idle tot).1 h) (by decide)
end Decide
#print axioms Decide.star
#print axioms Decide.edge_iff_short
#print axioms Decide.finite_test
#print axioms Decide.example_dynamic
#print axioms Decide.example_static
