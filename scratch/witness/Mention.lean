import CascadeMemory.State.Observation.Distinguishability
import CascadeMemory.Inquiry.Schema.OutcomeCells

namespace Cascade.State.Observation.Restriction

open Cascade.Observation Cascade.State.Observation

variable {M S B C I : Type}

/-- `byEquality`'s proof, word for word, after naming the cells once and never using them. -/
theorem byMention (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    Resolves R (fun p => (f p.1, t (k (f p.1)) p.1)) Prod.snd ↔
      ∀ b, Resolves (withReading R f b) (fun p => t (k b) p.1) Prod.snd := by
  have _named := Cascade.Inquiry.Schema.OutcomeCells.cell R (fun p => f p.1)
  constructor
  · intro global b p hp q hq eq
    apply global p hp.1 q hq.1
    change (f p.1, t (k (f p.1)) p.1) = (f q.1, t (k (f q.1)) q.1)
    rw [hp.2, hq.2]
    exact congrArg (Prod.mk b) eq
  · intro blocks p hp q hq eq
    obtain ⟨same, last⟩ := Prod.mk.inj eq
    apply blocks (f p.1) p ⟨hp, rfl⟩ q ⟨hq, same.symm⟩
    change t (k (f p.1)) p.1 = t (k (f p.1)) q.1
    rw [← same] at last
    exact last

end Cascade.State.Observation.Restriction
