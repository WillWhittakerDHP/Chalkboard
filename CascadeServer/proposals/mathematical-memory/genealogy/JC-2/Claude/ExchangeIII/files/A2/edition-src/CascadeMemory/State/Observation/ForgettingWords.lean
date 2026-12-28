import MG2
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans

/-!
# When some word forgets the beginning

For letters that act by arbitrary maps on `n` states, some word forgets the beginning exactly when for every two
beginnings some word leads them to one state, and then one of at most `(n - 1)(n² - 2n + 3) / 3` letters does
(`exists_forgetting_word_iff`).  The same holds when only the class of the state under a function `f` is wanted, at the
end of the word and ever after, with at most `n³ / 3` letters (`exists_forgetting_class_iff`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

open Inquiry.DisturbingTests.AdaptivePlans

variable {S A O : Type}

theorem exists_forgetting_class_iff [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, 3 * w.length ≤ Nat.card S ^ 3 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (G2.forgetting act f).2 h
  refine ⟨w, hl.trans (le_trans ?_ (Nat.pow_le_pow_left (G2.classes_le act f) 3)), hw⟩
  generalize Nat.card (Quotient (G2.fut act f)) = k
  rcases k with _ | t
  · simp
  · rw [Nat.add_sub_cancel, show (t + 1) ^ 2 + 3 - 2 * (t + 1) = t ^ 2 + 2 by
      have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
      omega]
    nlinarith [sq_nonneg t]

theorem exists_forgetting_word_iff [Finite S] (act : A → S → S) :
    (∃ w : List A, 3 * w.length ≤ (Nat.card S - 1) * (Nat.card S ^ 2 + 3 - 2 * Nat.card S) ∧
        ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  have e : Nat.card (Quotient (G2.fut act (id : S → S))) = Nat.card S :=
    (Nat.card_congr (Equiv.ofBijective (Quotient.mk (G2.fut act (id : S → S)))
      ⟨fun a b k => Quotient.exact k [], Quotient.mk_surjective⟩)).symm
  obtain ⟨w, hl, hw⟩ := (G2.forgetting act (id : S → S)).2 fun s s' => (h s s').imp fun w hw u => by
    change Acts.after act w s = Acts.after act w s' at hw
    rw [Acts.after_append, Acts.after_append, hw]
  exact ⟨w, e ▸ hl, fun s s' => by have := hw s s' []; rwa [List.append_nil] at this⟩

end Cascade.State.Observation.ResetWords
