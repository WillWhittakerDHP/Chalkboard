import CascadeMemory.Support.Separation.Gluing
import Organization.Supplier

set_option autoImplicit false

namespace Task

open Cascade G Frontier Frontier.Problem Reference _root_.Inquiry

def evalG (cs : List G) (refs : List GV) (dom : GV → List ℕ) (b w : Option ℕ) : Outcome × ℕ :=
  let σ := (certifiedFixing cs).1
  let cs' := reduceG σ cs
  let r := closureCoreW σ cs' (partOf cs') (.ans :: (cs'.flatMap G.vars ++ refs)) dom b w
  (r.1, r.2.1 + r.2.2.1)

theorem goal {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question) :
    (evalG (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict (semanticAnswerA A I q) := by sorry

end Task
