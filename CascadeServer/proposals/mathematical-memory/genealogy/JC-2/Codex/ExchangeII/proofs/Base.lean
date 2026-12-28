import Std
namespace Trial
variable {X Y O E : Type}
def common (r : X → Y → Prop) (s : X → Prop) := ∃ a, ∀ x, s x → r x a
def part (q : X → Y) (s : X → Prop) := ∃ a, ∀ x, s x → q x = a
def obs (s : X → Prop) (o : X → O) (q : X → Y) := ∀ x, s x → ∀ y, s y → o x = o y → q x = q y
def rel (s : X → Prop) (p : X → O → Prop) (q : X → Y) := ∀ x, s x → ∀ y, s y → ∀ c, p x c → p y c → q x = q y
def walk (d : E → X → X) (l : List E) (x : X) := l.foldl (fun y e => d e y) x
def lasts (d : E → X → X) (i : (X → Prop) → Prop) (s : X → Prop) :=
  ∀ l, i (fun y => ∃ x, s x ∧ walk d l x = y)
end Trial
