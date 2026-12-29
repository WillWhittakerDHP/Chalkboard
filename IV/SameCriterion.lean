import PairedChecks
import CellRoute
import EqualityRoute

namespace Cascade.State.Observation.Restriction

variable {M S B C I : Type}

theorem replacesViaCells (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    PairedChecks.Criterion R f t k := byCells R f t k

theorem replacesViaKernel (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    PairedChecks.Criterion R f t k := byEquality R f t k

end Cascade.State.Observation.Restriction
