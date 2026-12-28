import CascadeMemory.Withdrawal.Records.Revision

/-!
# Tables of the answers after correcting one past step

`correctionTable` lists the answers after replacing each step of a history in turn; it is the coarsest record that
answers every correction (`Cascade.Observation.Retention.view_coarsest`).  If the step to be corrected is known in
advance, the state before it and the composite of the later steps suffice (`run_set`).

`correctionTables_unbounded_iff` (`CorrectionTablesUnbounded`) says, for any finite set of states, when the number of
tables is unbounded in the length.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

variable {Q A : Type}

/-- The answers `g` to replacing each step in turn by each operation of `ops`. -/
def correctionTable (ops : Set (Q → Q)) (g : Q → A) (q : Q) (h : List (Q → Q)) : List (ops → A) :=
  (List.range h.length).map fun k r => g (run (h.set k r) q)

end Cascade.Withdrawal.Revision
