import CascadeMemory.Causation.Actual.CertificateForms

set_option autoImplicit false

namespace Cascade.Causation.Actual.MinimalEdits

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
  {f : (∀ i, α i) → Prop} {a : ∀ i, α i}

theorem claim_cbc2c (h : ∀ (i : ι) (x y : α i), x ≠ a i → y ≠ a i → x = y) :
    ∀ i, UpdatedCause f a i → ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S :=
  (exactForm_forall_iff a).2 (Or.inr h) f

theorem claim_c66bc {i : ι} (h : ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S) : UpdatedCause f a i :=
  mem_minimal_exactCertificate_imp_updatedCause h

end

theorem claim_c5179 :
    let f : (Fin 2 → Fin 3) → Prop := fun x => ¬ ((x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 1))
    let a : Fin 2 → Fin 3 := fun _ => 0
    UpdatedCause (α := fun _ => Fin 3) f a 1 ∧
      ¬ ∃ S, Minimal (ExactCertifies (α := fun _ => Fin 3) f a) S ∧ (1 : Fin 2) ∈ S := by
  intro f a
  refine ⟨(updatedCause_iff_mem_minimalDefeatingEdit _ _ _).2 ⟨![2, 1], ?_, ?_⟩, ?_⟩
  · simp only [MinimalDefeatingEdit, f, a]; decide +kernel
  · simp only [diff, a]; decide +kernel
  · simp only [minimal_iff_forall_lt, ExactCertifies, f, a]; decide +kernel

end Cascade.Causation.Actual.MinimalEdits
