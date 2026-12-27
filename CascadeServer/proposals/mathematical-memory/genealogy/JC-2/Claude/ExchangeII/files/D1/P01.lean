import CascadeMemory.Reference.Kinds.SuppliedMeaning
open Cascade Cascade.Reference Cascade.Reference.Kinds.SuppliedMeaning.Candidacy
/-- The input of `admitted` has no constraints or reports, so organization is idle: any two suppliers admit the same. -/
theorem P01.supplier_idle (A B : Atoms) (W : World) : AdmissibleA A input W ↔ AdmissibleA B input W :=
  ⟨fun h => ⟨h.dom, h.exist, by simp [input], h.rep⟩, fun h => ⟨h.dom, h.exist, by simp [input], h.rep⟩⟩
#print axioms P01.supplier_idle
