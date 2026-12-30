import Mathlib.Data.List.Basic

/-! CE-595 acceptance trial (formalizer-1): one small scratch lemma, Mathlib only. -/

namespace CE595ClaudeTrial

/-- Reversing a list and padding it with `n` copies of `a` gives a list in which `a`
occurs `n` more times than in the original list. -/
theorem count_reverse_append_replicate {α : Type*} [DecidableEq α]
    (l : List α) (a : α) (n : ℕ) :
    (l.reverse ++ List.replicate n a).count a = l.count a + n := by
  simp

end CE595ClaudeTrial
