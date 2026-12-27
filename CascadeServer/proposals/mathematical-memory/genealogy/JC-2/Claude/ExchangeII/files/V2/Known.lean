import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.State.Observation.ForgettingWords
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Remedies.RecurringTests
/-! NEW.md items got from the corpus alone (no edition file on the path). -/
set_option autoImplicit false
namespace V2.Known
open Inquiry.Resolution Cascade.Choice.Transversal Cascade.Settling Cascade.Settling.Remedies
open Cascade.Inquiry.DisturbingTests.AdaptivePlans Cascade.Inquiry.Issues.MentionSome Cascade.State.Observation.ResetWords
/-- B3 no. 3: two corpus lemmas. -/
theorem b3_3 {X ι O : Type} {I : Issue X} (hI : IsLowerSet I) (h0 : ∅ ∈ I) {t : ι → X → O} {Γ : Set X} {P : Finset (Set X)}
    (hP : ∀ K, K ∈ P ↔ K ⊆ Γ ∧ IsObstruction I K) {l : List ι} (hl : Greedy (fun i => {K | Breaks t i K}) P l)
    {B : Finset ι} (hB : Sufficient I t B Γ) : (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card :=
  hl.length_le fun K hK => (sufficient_iff_hits hI).1 hB K ((hP K).1 hK).1
    (Set.nonempty_iff_ne_empty.2 fun e => ((hP K).1 hK).2.1 (e ▸ h0)) ((hP K).1 hK).2.1
/-- B4 no. 1 up to the constant (n³): the corpus theorem on states, applied to classes. -/
theorem b4_1 {S A O : Type} [Finite S] (act : A → S → S) (f : S → O)
    (h : ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) :
    ∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  let r : Setoid S := ⟨fun s s' => ∀ u, f (after act u s) = f (after act u s'), fun _ _ => rfl, fun h u => (h u).symm,
    fun h h' u => (h u).trans (h' u)⟩
  let st : A → Quotient r → Quotient r := fun e => Quotient.map (act e) fun _ _ h u => h (e :: u)
  have hst (w : List A) (s : S) : after st w ⟦s⟧ = ⟦after act w s⟧ := by
    induction w generalizing s with
    | nil => rfl
    | cons e w ih => exact ih _
  have hiff (w : List A) (s s' : S) : after st w ⟦s⟧ = after st w ⟦s'⟧ ↔
      ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
    rw [hst, hst, Quotient.eq]; simp only [after, List.foldl_append]; rfl
  obtain ⟨w, hl, hw⟩ := (exists_forgetting_word_iff st).2 (Quotient.ind₂ fun s s' => (h s s').imp fun w => (hiff w s s').2)
  exact ⟨w, hl.trans (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective _ Quotient.mk_surjective) 3),
    fun s s' => (hiff w s s').1 (hw _ _)⟩
/-- B5 no. 2: two corpus theorems. -/
theorem b5_2 {X Y ι O : Type} [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Finset ι} {T : ℕ → Set ι} {W m : ℕ}
    {Γ : Set X} (hT : ∀ d, (T d).Nonempty) (hA : ∀ i ∈ A, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) (h : Settleable R t A m Γ) :
    SettleableOn R t T (A.card * (W + 1)) Γ :=
  settleableOn_of_recurs hT hA le_rfl ((settleable_iff_of_card_le le_rfl).2 ((settleable_iff_no_obstruction R t A Γ).1 ⟨m, h⟩))
#print axioms b5_2
#print axioms b3_3
#print axioms b4_1
end V2.Known
