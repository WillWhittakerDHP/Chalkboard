import Solo
import Assisted
import Cascade.PriorArt.Incomplete

namespace IndependentComparison
open Cascade.PriorArt.Incomplete
variable {M A : Type*}

theorem universal (R : Set M) (q : M → A) :
    Solo.guaranteed R q = certVal R q := by
  ext a
  change (∀ m ∈ R, q m = a) ↔ ∀ m ∈ R, a ∈ ({q m} : Set A)
  simp only [Set.mem_singleton_iff, eq_comm]

theorem supported (R : Set M) (q : M → A) :
    Assisted.guaranteed R q = certVal R q ∩ (q '' R) := by
  rw [← universal]
  ext a
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    exact ⟨h, m, hm, h m hm⟩
  · rintro ⟨h, m, hm, _⟩
    exact ⟨⟨m, hm⟩, h⟩

theorem agree_on_inhabited (R : Set M) (q : M → A) (h : R.Nonempty) :
    Assisted.guaranteed R q = Solo.guaranteed R q := by
  ext a
  exact ⟨fun x => x.2, fun x => ⟨h,x⟩⟩

theorem split_at_empty (q : M → A) :
    Solo.guaranteed ∅ q = Set.univ ∧ Assisted.guaranteed ∅ q = ∅ := by
  simp [Solo.guaranteed, Assisted.guaranteed]

end IndependentComparison
