import Std
namespace Drift
abbrev State := Bool × Int
def move (a : Bool) (s : State) : State :=
  (s.1, s.2 + if a = s.1 then 2 else -1)
def walk : List Bool → State → State
  | [], s => s
  | a :: w, s => walk w (move a s)
theorem injective (a : Bool) (s t : State) (h : move a s = move a t) : s = t := by
  rcases s with ⟨b,x⟩
  rcases t with ⟨c,y⟩
  simp [move] at h
  obtain ⟨rfl,e⟩ := h
  simp_all
theorem undo (a : Bool) (s : State) :
    walk [!s.1,!s.1,s.1] s = s ∧ ∃ w, walk w (move a s) = s := by
  refine ⟨?_,?_⟩
  · rcases s with ⟨b,x⟩; cases b <;> simp [walk,move] <;> omega
  · refine ⟨if a = s.1 then [!a,!a] else [a,!a],?_⟩
    rcases s with ⟨b,x⟩; cases b <;> cases a <;> simp [walk,move] <;> omega
theorem cost (w : List Bool) (x y : Int) :
    (walk w (false,x)).2 + (walk w (true,y)).2 = x+y+w.length := by
  induction w generalizing x y with
  | nil => simp [walk]
  | cons a w ih =>
    cases a <;> simp [walk,move,ih] <;> omega
theorem impossible (a : Bool) (w : List Bool)
    (p : walk (a::w) (false,0) = (false,0))
    (q : walk (a::w) (true,0) = (true,0)) : False := by
  have h := cost (a::w) 0 0
  rw [p,q] at h
  simp at h
  omega
#print axioms impossible
#print axioms undo
end Drift
