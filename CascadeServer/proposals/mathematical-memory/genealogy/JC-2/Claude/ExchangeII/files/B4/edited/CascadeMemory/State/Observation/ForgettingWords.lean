import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.State.Observation.ShortLists
import CascadeMemory.State.Observation.ResetWords

/-!
# When some word forgets the beginning

For letters that keep the state or reset it, a word forgets the beginning exactly when it contains a reset
(`ResetWords.determined_iff_reset`).  For letters that act by arbitrary maps on finitely many states, some word forgets
the beginning exactly when for every two beginnings some word leads them to one state (`exists_forgetting_word_iff`),
and then one does so within the cube of the number of states: merging one pair takes no more letters than there are
pairs, and every merging leaves fewer possible states.

The same holds, with the same cube, when only the class of the state under a function `f` is wanted, at the end of the
word and ever after (`exists_forgetting_class_iff`): the letters act on the classes.
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

open Inquiry.DisturbingTests.AdaptivePlans

variable {S A O : Type}

private theorem bound_le_cube (n : ℕ) : (n - 1) * n.choose 2 ≤ n ^ 3 :=
  (Nat.mul_le_mul (Nat.sub_le ..) (Nat.choose_le_pow ..)).trans (by rw [pow_succ' n 2])

theorem exists_forgetting_class_iff [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') :=
  ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩,
    fun h => (ShortLists.exists_reset_class f h).imp fun _ h => ⟨h.1.trans (bound_le_cube _), h.2⟩⟩

theorem exists_forgetting_word_iff [Finite S] (act : A → S → S) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' :=
  ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩,
    fun h => (ShortLists.exists_reset h).imp fun _ h => ⟨h.1.trans (bound_le_cube _), h.2⟩⟩

end Cascade.State.Observation.ResetWords
