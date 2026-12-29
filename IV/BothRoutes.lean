import PairedChecks

/-! The engineering lead's witness, beside the verification lead's: one statement proved by both routes at once. -/

namespace Cascade.State.Observation.PairedChecks

variable {M S B C I : Type}

theorem bothRoutes (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    Criterion R f t k ∧ Criterion R f t k := ⟨viaKernel R f t k, viaCells R f t k⟩

end Cascade.State.Observation.PairedChecks
