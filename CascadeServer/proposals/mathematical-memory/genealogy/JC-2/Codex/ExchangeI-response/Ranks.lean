import Std
namespace Ranks
variable {S : Type} (R : S → (S → Prop) → Prop) (G : S → Prop)
inductive Plan : S → Nat → Prop where
  | done {s} : G s → Plan s 0
  | weaken {s n} : Plan s n → Plan s (n+1)
  | step {s U n} : R s U → (∀ u, U u → Plan u n) → Plan s (n+1)

def win : Nat → S → Prop
  | 0, s => G s
  | n+1, s => win n s ∨ ∃ U, R s U ∧ ∀ u, U u → win n u

theorem rank (n : Nat) (s : S) : win R G n s ↔ Plan R G s n := by
  induction n generalizing s with
  | zero =>
    constructor
    · exact fun h => .done h
    · intro p
      cases p with
      | done h => exact h
  | succ n ih =>
    rw [win]
    constructor
    · rintro (h | ⟨U,r,h⟩)
      · exact .weaken ((ih s).mp h)
      · exact .step r (fun u hu => (ih u).mp (h u hu))
    · intro p
      cases p with
      | weaken h => exact .inl ((ih _).mpr h)
      | step r h => exact .inr ⟨_,r,fun u hu => (ih u).mpr (h u hu)⟩

theorem first {n : Nat} {s : S} (h : win R G n s)
    (m : ∀ j, j < n → ¬ win R G j s) :
    Plan R G s n ∧ ∀ k, Plan R G s k → n ≤ k := by
  refine ⟨(rank R G n s).mp h, ?_⟩
  intro k p
  exact Nat.le_of_not_lt fun lt => m k lt ((rank R G k s).mpr p)
end Ranks
