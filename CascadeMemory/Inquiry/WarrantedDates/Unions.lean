import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-!
# Warranted dates of a union

The dates warranted by two families together are those warranted by each.
-/

namespace Cascade.Inquiry.WarrantedDates

variable {Η T : Type*}

theorem warranted_union (H K : Set Η) (C : Η → T → Prop) :
    warranted (H ∪ K) C = warranted H C ∩ warranted K C :=
  Set.Subset.antisymm
    (fun _ ht => ⟨warranted_anti Set.subset_union_left C ht, warranted_anti Set.subset_union_right C ht⟩)
    (fun _ ht h hh => hh.elim (ht.1 h) (ht.2 h))

end Cascade.Inquiry.WarrantedDates
