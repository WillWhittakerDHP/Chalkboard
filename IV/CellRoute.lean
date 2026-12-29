import CascadeMemory.State.Observation.Distinguishability
import CascadeMemory.Inquiry.Schema.OutcomeCells

namespace Cascade.State.Observation.Restriction

open Cascade.Observation Cascade.State.Observation

variable {M S B C I : Type}

open Cascade.Inquiry.Schema.OutcomeCells (cell)

theorem byCells (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    Resolves R (fun p => (f p.1, t (k (f p.1)) p.1)) Prod.snd ↔
      ∀ b, Resolves (withReading R f b) (fun p => t (k b) p.1) Prod.snd := by
  let channel := fun (p : M × S) => (f p.1, t (k (f p.1)) p.1)
  let part := cell R (fun p => f p.1)
  have localize : Resolves R channel Prod.snd ↔
      ∀ b, Resolves (part b) channel Prod.snd := by
    constructor
    · intro global b p hp q hq equal
      exact global p hp.1 q hq.1 equal
    · intro blocks p hp q hq equal
      have same : f p.1 = f q.1 := (Prod.mk.inj equal).1
      exact blocks (f p.1) p ⟨hp, rfl⟩ q ⟨hq, same.symm⟩ equal
  refine localize.trans ?_
  apply forall_congr'
  intro b
  have inside : ∀ p ∈ part b, channel p = (b, t (k b) p.1) := by
    intro p hp
    unfold channel
    rw [show f p.1 = b from hp.2]
  constructor
  · intro block p hp q hq eq
    apply block p hp q hq
    rw [inside p hp, inside q hq]
    exact congrArg (Prod.mk b) eq
  · intro block p hp q hq eq
    rw [inside p hp, inside q hq] at eq
    exact block p hp q hq (Prod.mk.inj eq).2

end Cascade.State.Observation.Restriction
