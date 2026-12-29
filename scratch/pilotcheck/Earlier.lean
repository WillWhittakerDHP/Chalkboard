import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import CascadeMemory.Withdrawal.Ledgers.EntryLedgerDepth
import CascadeMemory.Causation.Actual.CertificateForms

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

theorem claim_c2944 (S : State P D) {w w' : List (Op P D)} (h : ∀ o, o ∈ w ↔ o ∈ w') (p : P) (d : D) :
    status (runOps act S w) p d = status (runOps act S w') p d := by
  simp only [status_runOps_closed, h]

theorem claim_c38ff (S : State P D) (w : List (Op P D)) (p : P) :
    p ∈ inForce (runOps act S w) ↔ reach S p {d | Op.withdraw d ∈ w} {d | Op.accept p d ∈ w} := by
  rw [mem_inForce_iff_status, reach]
  apply exists_congr
  intro d
  rw [status_runOps_closed]
  simp only [Set.mem_ofPred_eq]
  by_cases h1 : Op.withdraw d ∈ w
  · simp [h1]
  · cases hs : status S p d <;> by_cases h2 : Op.accept p d ∈ w <;> simp [h1, h2]

end Cascade.Withdrawal.Ledgers.EntryLedger

namespace Cascade.Causation.Actual.MinimalEdits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
  {f : (∀ i, α i) → Prop} {a : ∀ i, α i}

theorem claim_cd513 (h : ∀ (i : ι) (x y : α i), x ≠ a i → y ≠ a i → x = y) (i : ι) :
    UpdatedCause f a i ↔ ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S :=
  ⟨(exactForm_forall_iff a).2 (Or.inr h) f i, mem_minimal_exactCertificate_imp_updatedCause⟩

end Cascade.Causation.Actual.MinimalEdits

namespace Cascade.Abstraction.Bridges

universe u w

theorem claim_ca86c {V : Type u} {β : Type w} (R : V → V → Prop) (f : V → β) :
    Coarse R f = CoarseO R (fun v b => f v = b) := rfl

end Cascade.Abstraction.Bridges
