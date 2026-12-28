import RC
import Drift
open Classical
namespace Drift
open RC
def demo : Device State Bool Unit := ⟨fun _ _ => (), move⟩
theorem transport (w : List Bool) (s : State) : run demo w s = walk w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (move a s)
theorem silent (w : List Bool) (s t : State) : tr demo w s = tr demo w t := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons ()) (ih (move a s) (move a t))
theorem failure : NoMerge demo ∧ Undoable demo ∧ ¬ NothingLost demo := by
  refine ⟨fun a s t _ e => injective a s t e, ?_, ?_⟩
  · intro a s
    obtain ⟨w,h⟩ := (undo a s).2
    exact ⟨w, (transport w _).trans h⟩
  · intro h
    let s : State := (false,0)
    let t : State := (true,0)
    let C : Finset State := {s,t}
    have hs : s ∈ cell demo C id [false] s := mem_cell.2 ⟨by simp [C],rfl⟩
    have ht : t ∈ cell demo C id [false] s := mem_cell.2 ⟨by simp [C],silent _ _ _⟩
    obtain ⟨w,hw⟩ := (h C id _ (returned_her id) (.done fun _ _ => rfl) false s (by simp [C])).play s hs
    have p := hw s (mem_cell.2 ⟨hs,rfl⟩)
    have q := hw t (mem_cell.2 ⟨ht,silent _ _ _⟩)
    exact impossible false w ((transport w (move false s)).symm.trans p)
      ((transport w (move false t)).symm.trans q)
#print axioms failure
end Drift
