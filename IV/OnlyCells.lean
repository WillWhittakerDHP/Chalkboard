import Mathlib

/-!
# Decoding a label from the answer cells alone

The input is the set of possible labels in each cell. A partial decoder can
be left undefined off the occupied cells. Keeping just which cells are
occupied loses even the existence of a decoder.
-/

namespace OnlyCells

variable {I S : Type*}

def CanRead (X : I → Set S) : Prop :=
  ∃ d : I → Option S, ∀ i s, s ∈ X i → d i = some s

theorem canRead_iff (X : I → Set S) :
    CanRead X ↔ ∀ i, (X i).Subsingleton := by
  constructor
  · rintro ⟨d, hd⟩ i s hs t ht
    exact Option.some.inj ((hd i s hs).symm.trans (hd i t ht))
  · intro h
    classical
    have one : ∀ i, ∃ a : Option S, ∀ s ∈ X i, a = some s := by
      intro i
      by_cases e : (X i).Nonempty
      · obtain ⟨a, ha⟩ := e
        exact ⟨some a, fun s hs => congrArg some (h i ha hs)⟩
      · exact ⟨none, fun s hs => (e ⟨s, hs⟩).elim⟩
    choose d hd using one
    exact ⟨d, hd⟩

theorem loses_answer :
    ∃ X Y : Bool → Set Bool,
      (∀ i, (X i).Nonempty ↔ (Y i).Nonempty) ∧
      (⋃ i, X i) = (⋃ i, Y i) ∧ CanRead X ∧ ¬ CanRead Y := by
  refine ⟨fun i => {i}, fun _ => Set.univ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact iff_of_true ⟨i,rfl⟩ ⟨i,Set.mem_univ i⟩
  · ext i
    exact iff_of_true (Set.mem_iUnion.mpr ⟨i,rfl⟩)
      (Set.mem_iUnion.mpr ⟨i, Set.mem_univ i⟩)
  · exact (canRead_iff _).2 fun i => Set.subsingleton_singleton
  · intro h
    have eq : true = false := (canRead_iff _).1 h false (Set.mem_univ true) (Set.mem_univ false)
    cases eq

end OnlyCells
