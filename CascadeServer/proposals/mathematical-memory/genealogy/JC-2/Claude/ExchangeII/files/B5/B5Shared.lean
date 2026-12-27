import Mathlib.Order.Concept
import Mathlib.Order.Minimal
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Common responses, and families of tests that leave one

`Shared R S`: one response is acceptable (`R x y`) at every member of `S`; the upper polar of `S` is nonempty.  For a
question with one answer everywhere take `R x a := q x = a`; the single lemma `shared_eq_iff` then turns every
statement about "a common answer" into one about pairs.
-/

namespace B5
variable {X Y A ι O P : Type*}

/-- Some response is acceptable throughout `S`. -/
def Shared (R : X → Y → Prop) (S : Set X) : Prop := ∃ y, ∀ x ∈ S, R x y

variable {R : X → Y → Prop} {S T Γ : Set X} {q : X → A}

theorem shared_iff_upperPolar : Shared R S ↔ (upperPolar R S).Nonempty := Iff.rfl

theorem Shared.mono (h : Shared R S) (hT : T ⊆ S) : Shared R T := h.imp fun _ hy x hx => hy x (hT hx)

theorem shared_empty [Nonempty Y] : Shared R (∅ : Set X) := ⟨Classical.arbitrary Y, by simp⟩

theorem shared_singleton {x : X} : Shared R {x} ↔ ∃ y, R x y := by simp [Shared]

/-- The one pairs lemma; for a nonempty set no answer need be supplied. -/
theorem shared_eq_iff_of (h : S.Nonempty ∨ Nonempty A) :
    Shared (fun x a => q x = a) S ↔ ∀ x ∈ S, ∀ y ∈ S, q x = q y := by
  refine ⟨fun ⟨a, ha⟩ x hx y hy => (ha x hx).trans (ha y hy).symm, fun hp => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · have := h.resolve_left (by simp)
    exact shared_empty
  · exact ⟨q y, fun x hx => hp x hx y hy⟩

theorem shared_eq_iff [Nonempty A] : Shared (fun x a => q x = a) S ↔ ∀ x ∈ S, ∀ y ∈ S, q x = q y :=
  shared_eq_iff_of (.inr ‹_›)

/-- An answer in a product is common exactly when each coordinate is. -/
theorem shared_pi_iff {W : Type*} {B : W → Type*} {f : X → ∀ w, B w} :
    Shared (fun x a => f x = a) S ↔ ∀ w, Shared (fun x a => f x w = a) S := by
  simp only [Shared, funext_iff]
  exact ⟨fun ⟨a, h⟩ w => ⟨a w, fun x hx => h x hx w⟩, fun h => ⟨fun w => (h w).choose, fun x hx w => (h w).choose_spec x hx⟩⟩

/-- Cells of a relation `K` between situations and readings. -/
theorem forall_shared_cells_iff [Nonempty A] {K : X → O → Prop} :
    (∀ o, Shared (fun x a => q x = a) {x | x ∈ Γ ∧ K x o}) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, (∃ o, K x o ∧ K y o) → q x = q y := by
  simp only [shared_eq_iff]
  exact ⟨fun h x hx y hy ⟨o, h1, h2⟩ => h o x ⟨hx, h1⟩ y ⟨hy, h2⟩, fun h o x hx y hy => h x hx.1 y hy.1 ⟨o, hx.2, hy.2⟩⟩

/-! ## Smallest sets with no common response -/

/-- For one answer everywhere these are the pairs with different answers. -/
theorem minimal_not_shared_eq_iff [Nonempty A] :
    Minimal (fun S => ¬ Shared (fun x a => q x = a) S) S ↔ ∃ x y, q x ≠ q y ∧ S = {x, y} := by
  have two {x y : X} : ¬ Shared (fun x a => q x = a) {x, y} ↔ q x ≠ q y := by
    rw [not_iff_not, shared_eq_iff]
    exact ⟨fun h => h x (by simp) y (by simp), fun h => by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [h]⟩
  constructor
  · intro h
    have hn := h.1
    simp only [shared_eq_iff, not_forall] at hn
    obtain ⟨x, hx, y, hy, hq⟩ := hn
    exact ⟨x, y, hq, h.eq_of_superset (two.2 hq) (Set.pair_subset hx hy)⟩
  · rintro ⟨x, y, hq, rfl⟩
    refine ⟨two.2 hq, fun T hT hs => ?_⟩
    simp only [shared_eq_iff, not_forall] at hT
    obtain ⟨u, hu, v, hv, huv⟩ := hT
    have := hs hu; have := hs hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rintro z (rfl | rfl) <;> aesop

/-- When every failure contains a smallest one, no failure means no smallest one. -/
theorem not_iff_exists_minimal {F : Set X → Prop} (hF : ∀ S T, S ⊆ T → F S → F T) (hc : F S → ∃ T ⊆ S, Minimal F T) :
    F S ↔ ∃ T ⊆ S, Minimal F T := ⟨hc, fun ⟨_, h, hT⟩ => hF _ _ h hT.1⟩

/-- `Shared (≠)` fails only on the whole space, so the number of members needed to see a failure is its size. -/
theorem shared_ne_iff : Shared (fun x a : X => a ≠ x) S ↔ S ≠ Set.univ := by
  simp only [Shared, Set.ne_univ_iff_exists_notMem]
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun ha => h a ha rfl⟩, fun ⟨a, h⟩ => ⟨a, fun x hx e => h (e ▸ hx)⟩⟩

/-! ## Families of tests -/

/-- Having read every test of `J`, one is left with a set that has a common answer. -/
theorem forall_shared_joint_iff [Nonempty A] {t : ι → X → O} {J : Set ι} :
    (∀ x ∈ Γ, Shared (fun x a => q x = a) {x' | x' ∈ Γ ∧ ∀ i ∈ J, t i x' = t i x}) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  simp only [shared_eq_iff]
  constructor
  · intro h x hx y hy hq
    by_contra! hn
    exact hq (h y hy x ⟨hx, hn⟩ y ⟨hy, fun _ _ => rfl⟩)
  · intro h x _ y hy z hz
    by_contra hq
    obtain ⟨i, hi, hne⟩ := h y hy.1 z hz.1 hq
    exact hne ((hy.2 i hi).trans (hz.2 i hi).symm)

/-- Every upward-closed family of sets of tests is "the sets that separate what a two-valued question tells apart". -/
theorem exists_separates_of_isUpperSet {ι : Type*} {F : Set (Set ι)} (hF : IsUpperSet F) :
    ∃ t : ι → {M // M ∉ F} × Bool → Set ι × Option Bool,
      ∀ B, B ∈ F ↔ ∀ x y : {M // M ∉ F} × Bool, x.2 ≠ y.2 → ∃ i ∈ B, t i x ≠ t i y := by
  classical
  refine ⟨fun i x => (x.1.1, if i ∈ x.1.1 then none else some x.2), fun B => ⟨?_, fun h => ?_⟩⟩
  · rintro hB ⟨⟨M, hM⟩, b⟩ ⟨⟨M', hM'⟩, b'⟩ hb
    obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
    refine ⟨i, hi, fun e => ?_⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact hb (by simpa [hiM] using e)
  · by_contra hB
    obtain ⟨i, hi, hne⟩ := h (⟨B, hB⟩, true) (⟨B, hB⟩, false) (by simp)
    exact hne (by simp [hi])

/-! ## Greedy covers -/

/-- `l` picks, each time, a set that covers as many of the remaining points as any. -/
def Greedy (S : ι → Set X) (P : Finset X) (l : List ι) [∀ i, DecidablePred (· ∈ S i)] : Prop :=
  match l with
  | [] => True
  | i :: l => (∃ a ∈ P, a ∈ S i) ∧ (∀ j, (P.filter (· ∈ S j)).card ≤ (P.filter (· ∈ S i)).card) ∧
      Greedy S (P.filter (· ∉ S i)) l

theorem Greedy.length_le {S : ι → Set X} [∀ i, DecidablePred (· ∈ S i)] {B : Finset ι} {l : List ι} {P : Finset X}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) : (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card := by
  classical
  induction l generalizing P with
  | nil => simpa using mul_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (Nat.cast_nonneg B.card)
  | cons i l ih =>
    obtain ⟨⟨a, ha, -⟩, hmax, hl'⟩ := hl
    have ih := ih hl' fun a ha => hB a (Finset.mem_filter.1 ha).1
    obtain ⟨j, hj, -⟩ := hB a ha
    have hB1 : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
    have hP : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
    have hcov : P.card ≤ B.card * (P.filter (· ∈ S i)).card :=
      (Finset.card_le_card (t := B.biUnion fun j => P.filter (· ∈ S j)) fun a ha => by
        obtain ⟨j, hj, h⟩ := hB a ha
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ha, h⟩⟩).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hmax j)
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S i)
    rcases (P.filter (· ∉ S i)).eq_empty_or_nonempty with h0 | h0
    · cases l with
      | nil =>
        have := Real.log_natCast_nonneg P.card
        simp only [List.length_singleton, Nat.cast_one]
        nlinarith
      | cons => rw [h0] at hl'; exact absurd hl'.1 (by simp)
    · have hm : (0 : ℝ) < (P.filter (· ∉ S i)).card := by exact_mod_cast Finset.card_pos.2 h0
      generalize (P.filter (· ∉ S i)).card = m at *
      generalize (P.filter (· ∈ S i)).card = c at *
      have hsum : (c : ℝ) + m = P.card := by exact_mod_cast hsum
      have hcov : (P.card : ℝ) ≤ B.card * c := by exact_mod_cast hcov
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm hP)
      rw [Real.log_div hm.ne' hP.ne'] at hlog
      have h1 : (B.card : ℝ) * (m / P.card - 1) ≤ -1 := by
        rw [show (m : ℝ) / P.card - 1 = -(c / P.card) by rw [← hsum] at hP ⊢; field_simp; ring, mul_neg, neg_le_neg_iff,
          ← mul_div_assoc, le_div_iff₀ hP]
        linarith
      push_cast [List.length_cons]
      nlinarith [mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hB1)]

/-- A greedy list goes on to a cover, as soon as there is one. -/
theorem Greedy.exists_append {S : ι → Set X} [∀ i, DecidablePred (· ∈ S i)] {l : List ι} {P : Finset X}
    (hl : Greedy S P l) (h : ∀ a ∈ P, ∃ j, a ∈ S j) :
    ∃ l', Greedy S P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ S j := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing P l with | _ n ih =>
  subst hn
  have step {i : ι} {l : List ι} (hi : ∃ a ∈ P, a ∈ S i)
      (hm : ∀ j, (P.filter (· ∈ S j)).card ≤ (P.filter (· ∈ S i)).card) (hl : Greedy S (P.filter (· ∉ S i)) l) :
      ∃ l', Greedy S P (i :: l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ i :: l ++ l', a ∈ S j := by
    obtain ⟨a, ha, hai⟩ := hi
    obtain ⟨l', h1, h2⟩ := ih _ (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, ha, by simpa using hai⟩)) hl
      (fun a ha => h a (Finset.mem_filter.1 ha).1) rfl
    refine ⟨l', ⟨⟨a, ha, hai⟩, hm, h1⟩, fun b hb => ?_⟩
    by_cases hbi : b ∈ S i
    · exact ⟨i, by simp, hbi⟩
    · obtain ⟨j, hj, hbj⟩ := h2 b (Finset.mem_filter.2 ⟨hb, hbi⟩)
      exact ⟨j, List.mem_cons_of_mem _ hj, hbj⟩
  cases l with
  | cons i l => exact step hl.1 hl.2.1 hl.2.2
  | nil =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], trivial, by simp⟩
    obtain ⟨j, hj⟩ := h a ha
    let c (i : ι) := (P.filter (· ∈ S i)).card
    have hb : BddAbove (Set.range c) := ⟨P.card, by rintro _ ⟨i, rfl⟩; exact Finset.card_filter_le _ _⟩
    obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty_iff_nonempty.2 ⟨j⟩) hb
    have hm (k : ι) : c k ≤ c i := hi ▸ le_csSup hb ⟨k, rfl⟩
    have : 0 < c i := (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hj⟩⟩).trans_le (hm j)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 this
    obtain ⟨l', h1, h2⟩ := step (l := []) ⟨b, Finset.mem_filter.1 hb⟩ hm trivial
    exact ⟨i :: l', h1, h2⟩

end B5
