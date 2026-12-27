import CascadeMemory.Organization.Occupancy.MixedWords
import CascadeMemory.Organization.Occupancy.OperationMonoids

/-!
# Last effective writes, one theorem for four recursions

Calibration copy, not corpus material.  A letter may write a coordinate, by a rule that reads a context, and moves the
context.  `last` is the last effective write.  `final_eq` is the only induction on configurations.  The four recursions
of the corpus are cases: `lastRep` and `lastIns` with no context, `lastWrite` with the occupancy, and `early` with
"something was installed" (`lastRep_eq`, `lastIns_eq`, `lastWrite_eq`, `early_eq`).  Composition of words is one
statement (`last_append`).

* **Exceptional case.**  With a context that no letter writes through, `last` is the last entry of a filtered list
  (`last_eq_getLast?`).  `lastWrite` is not of that form (`lastWrite_needs_context`).
* **Cost.**  `lastRep` unfolds at a letter by computation.  As the last entry of a filtered list it does not
  (`Reduction`).
-/

set_option autoImplicit false

namespace Calibration.Compression.LastWrites
open Cascade.Organization.Occupancy

section general
variable {A O S V : Type} (g : O → A → O) (c : O → A → Option V)

def last : List A → O → Option V
  | [], _ => none
  | a :: w, o => (last w (g o a)).or (c o a)

theorem last_append (w w' : List A) (o : O) :
    last g c (w ++ w') o = (last g c w' (w.foldl g o)).or (last g c w o) := by
  induction w generalizing o with
  | nil => simp [last]
  | cons a w ih => simp [last, ih, Option.or_assoc]

/-- `x` reads the context and `y` the coordinate of a state on which letters act. -/
theorem final_eq {act : A → S → S} {x : S → O} {y : S → V} (hx : ∀ a s, x (act a s) = g (x s) a)
    (hy : ∀ a s, y (act a s) = (c (x s) a).getD (y s)) (w : List A) (s : S) :
    y (w.foldl (fun s a => act a s) s) = (last g c w (x s)).getD (y s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, ih, hx, hy, last]
    cases last g c w (g (x s) a) <;> simp

theorem last_eq_getLast? {h : A → Option V} (hc : ∀ o a, c o a = h a) (w : List A) (o : O) :
    last g c w o = (w.filterMap h).getLast? := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    rw [last, ih, hc]
    cases ha : h a with
    | none => rw [List.filterMap_cons_none ha, Option.or_none]
    | some v => rw [List.filterMap_cons_some ha, List.getLast?_cons]; cases (w.filterMap h).getLast? <;> rfl

/-- The context before the last effective write is all that matters of the context. -/
theorem last_congr {o o' : O} (R : O → O → Prop) (hg : ∀ o o' a, R o o' → R (g o a) (g o' a))
    (hc : ∀ o o' a, R o o' → c o a = c o' a) (h : R o o') (w : List A) : last g c w o = last g c w o' := by
  induction w generalizing o o' with
  | nil => rfl
  | cons a w ih => rw [last, last, ih (hg _ _ a h), hc _ _ a h]

end general

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

section constituents
open Replacement

omit [DecidableEq R] in
theorem lastRep_eq (k : K) (w : List (RIOp R K V)) : lastRep k w = last (fun _ _ => ()) (fun _ => headRep k) w () := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [lastRep, last, ih]

omit [DecidableEq K] in
theorem lastIns_eq (r : R) (w : List (RIOp R K V)) : lastIns r w = last (fun _ _ => ()) (fun _ => headIns r) w () := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [lastIns, last, ih]

/-- The corpus proves these by one induction each. -/
theorem runRI_cond (σ : Config R K V) (w : List (RIOp R K V)) (k : K) :
    (runRI σ w).cond k = (lastRep k w).getD (σ.cond k) := by
  rw [lastRep_eq]
  refine final_eq _ _ (act := RIOp.act) (x := fun _ => ()) (y := fun σ => σ.cond k) (fun _ _ => rfl) (fun a σ => ?_) w σ
  cases a <;> simp only [RIOp.act, repair, install, headRep, Function.update_apply]
  · split_ifs <;> rfl
  · rfl

theorem runRI_occ (σ : Config R K V) (w : List (RIOp R K V)) (r : R) :
    (runRI σ w).occ r = (lastIns r w).getD (σ.occ r) := by
  rw [lastIns_eq]
  refine final_eq _ _ (act := RIOp.act) (x := fun _ => ()) (y := fun σ => σ.occ r) (fun _ _ => rfl) (fun a σ => ?_) w σ
  cases a <;> simp only [RIOp.act, repair, install, headIns, Function.update_apply]
  · rfl
  · split_ifs <;> rfl

end constituents

section targets
open TargetTraces
open Replacement (Config install repair repairRole)

/-- What a letter writes at `k` when the occupancy is `o`. -/
def write (k : K) (o : R → K) : Letter R K V → Option V
  | .rep j v => if k = j then some v else none
  | .ins _ _ => none
  | .role r v => if k = o r then some v else none

theorem lastWrite_eq (w : List (Letter R K V)) (o : R → K) (k : K) :
    lastWrite w o k = last (fun o a => a.actOcc o) (write k) w o := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    rw [last, ← ih]
    cases a with
    | ins => simp [lastWrite, lastWriteAux, write, Letter.actOcc]
    | rep | role =>
      simp only [lastWrite, lastWriteAux, write, Letter.actOcc]
      rw [lastWriteAux_eq]
      simp only [lastWrite, Function.update_apply]

theorem run_eq_foldl (w : List (Letter R K V)) (σ : Config R K V) : run w σ = w.foldl (fun σ a => a.act σ) σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih => exact ih _

omit [DecidableEq K] in
theorem occAfter_eq_foldl (w : List (Letter R K V)) (o : R → K) : occAfter w o = w.foldl (fun o a => a.actOcc o) o := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => exact ih _

theorem run_cond_eq (w : List (Letter R K V)) (σ : Config R K V) (k : K) :
    (run w σ).cond k = (lastWrite w σ.occ k).getD (σ.cond k) := by
  rw [run_eq_foldl, lastWrite_eq]
  refine final_eq _ _ (act := Letter.act) (x := fun σ => σ.occ) (y := fun σ => σ.cond k) (fun a σ => act_occ a σ)
    (fun a σ => ?_) w σ
  cases a <;> simp only [Letter.act, repair, install, repairRole, write, Function.update_apply] <;> try rfl
  all_goals split_ifs <;> rfl

theorem lastWrite_append (w w' : List (Letter R K V)) (o : R → K) (k : K) :
    lastWrite (w ++ w') o k = (lastWrite w' (occAfter w o) k).or (lastWrite w o k) := by
  simp only [lastWrite_eq, occAfter_eq_foldl, last_append]

/-- No rule that ignores the occupancy gives `lastWrite`: one role repair, two occupancies. -/
theorem lastWrite_needs_context : ¬ ∃ h : Bool → Letter Unit Bool Bool → Option Bool, ∀ w o k,
    lastWrite w o k = (w.filterMap (h k)).getLast? := by
  rintro ⟨h, H⟩
  have h1 := H [.role () true] (fun _ => true) true
  have h2 := H [.role () true] (fun _ => false) true
  exact absurd (h1.trans h2.symm) (by decide)

end targets

section early
open Replacement

/-- With one role: what a letter writes at the first occupant, given whether something was installed before it. -/
def first (b : Bool) : Op Unit K V → Option V
  | .role _ v => if b then none else some v
  | .ins _ _ => none

def isIns : Op Unit K V → Bool
  | .role _ _ => false
  | .ins _ _ => true

omit [DecidableEq K] in
theorem last_first_true (w : List (Op Unit K V)) : last (fun b a => b || isIns a) first w true = none := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [last, ih, first]

omit [DecidableEq K] in
theorem early_eq (w : List (Op Unit K V)) : early w = last (fun b a => b || isIns a) first w false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | role => simp [last, early, ih, first, isIns]
    | ins => exact (by rw [last_first_true]; rfl : none = (last _ first w true).or none)

end early

namespace Reduction
open Replacement

example (k : K) (o : RIOp R K V) (w : List (RIOp R K V)) : lastRep k (o :: w) = (lastRep k w).or (headRep k o) := rfl

example (k : K) (o : RIOp R K V) (w : List (RIOp R K V)) :
    ((o :: w).filterMap (headRep k)).getLast? = ((w.filterMap (headRep k)).getLast?).or (headRep k o) := by
  fail_if_success rfl
  rw [← last_eq_getLast? (fun _ : Unit => fun _ => ()) (fun _ => headRep k) (fun _ _ => rfl) (o :: w) (),
    ← last_eq_getLast? (fun _ : Unit => fun _ => ()) (fun _ => headRep k) (fun _ _ => rfl) w ()]
  rfl

end Reduction

#print axioms final_eq
#print axioms runRI_cond
#print axioms run_cond_eq
#print axioms lastWrite_append
#print axioms early_eq
#print axioms lastWrite_needs_context

end Calibration.Compression.LastWrites
