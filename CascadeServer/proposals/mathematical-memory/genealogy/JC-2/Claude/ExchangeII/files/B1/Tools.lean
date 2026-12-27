import Mathlib

/-!
# Two counting tools

Neither mentions acts.  Both proofs follow the ones in the corpus (`Choice.Transversal.Covers`,
`Records.Determination.InclusionExclusion`); this edition found nothing in acts that would shorten them.
-/

set_option autoImplicit false

namespace Tools

/-! ## Greedy covers -/

open Classical in
def Greedy {α ι : Type*} (S : ι → Set α) : Finset α → List ι → Prop
  | _, [] => True
  | P, i :: l => (∃ a ∈ P, a ∈ S i) ∧ (∀ j, (P.filter (· ∈ S j)).card ≤ (P.filter (· ∈ S i)).card) ∧
      Greedy S (P.filter (· ∉ S i)) l

theorem Greedy.length_le {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) :
    (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card := by
  classical
  suffices h : (l.length : ℚ) ≤ harmonic P.card * B.card by
    have h' : (l.length : ℝ) ≤ (harmonic P.card : ℝ) * B.card := by exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_right (harmonic_le_one_add_log _) (Nat.cast_nonneg _))
  have drop : ∀ m c : ℕ, 0 < m + c → (c : ℚ) / (m + c : ℕ) ≤ harmonic (m + c) - harmonic m := by
    intro m c hpos
    rw [harmonic, harmonic, Finset.sum_range_add, add_sub_cancel_left, div_eq_mul_inv, ← nsmul_eq_mul]
    nth_rw 1 [← Finset.card_range c]
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + k + 1 ≤ m + c))
  induction l generalizing P with
  | nil =>
    have : (0 : ℚ) ≤ harmonic P.card := Finset.sum_nonneg fun _ _ => by positivity
    simpa using mul_nonneg this (Nat.cast_nonneg B.card)
  | cons i l ih =>
    obtain ⟨⟨a, ha, -⟩, hmax, hl⟩ := hl
    have ih := ih hl fun a ha => hB a (Finset.mem_filter.1 ha).1
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S i)
    have hcov : P.card ≤ B.card * (P.filter (· ∈ S i)).card := by
      refine (Finset.card_le_card (t := B.biUnion fun j => P.filter (· ∈ S j)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hmax j)
      obtain ⟨j, hj, h⟩ := hB a ha
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ha, h⟩⟩
    have hP : 0 < P.card := Finset.card_pos.2 ⟨a, ha⟩
    generalize (P.filter (· ∈ S i)).card = c at *
    generalize (P.filter (· ∉ S i)).card = m at *
    generalize P.card = n at *
    obtain rfl : n = m + c := by omega
    have h1 : (1 : ℚ) ≤ c / (m + c : ℕ) * B.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hP), one_mul, mul_comm]
      exact_mod_cast hcov
    have h2 := mul_le_mul_of_nonneg_right (drop m c hP) (Nat.cast_nonneg (α := ℚ) B.card)
    push_cast [List.length_cons] at *
    linarith

theorem Greedy.exists_append {α ι : Type*} {S : ι → Set α} {l : List ι} {P : Finset α} (hl : Greedy S P l)
    (hS : ∀ a ∈ P, ∃ j, a ∈ S j) : ∃ l', Greedy S P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ S j := by
  classical
  induction l generalizing P with
  | cons i l ih =>
    obtain ⟨h1, h2, hl⟩ := hl
    obtain ⟨l', hg, hc⟩ := ih hl fun a ha => hS a (Finset.mem_filter.1 ha).1
    refine ⟨l', ⟨h1, h2, hg⟩, fun a ha => ?_⟩
    by_cases h : a ∈ S i
    · exact ⟨i, by simp, h⟩
    · obtain ⟨j, hj, hja⟩ := hc a (Finset.mem_filter.2 ⟨ha, h⟩)
      exact ⟨j, List.mem_cons_of_mem _ hj, hja⟩
  | nil =>
    clear hl
    induction P using Finset.strongInduction with
    | H P ih =>
      obtain rfl | ⟨a, ha⟩ := P.eq_empty_or_nonempty
      · exact ⟨[], trivial, by simp⟩
      obtain ⟨j, hj⟩ := hS a ha
      have hb : BddAbove (Set.range fun j => (P.filter (· ∈ S j)).card) :=
        ⟨P.card, by rintro _ ⟨j, rfl⟩; exact Finset.card_filter_le _ _⟩
      obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty_iff_nonempty.2 ⟨j⟩) hb
      have hmax : ∀ k, (P.filter (· ∈ S k)).card ≤ (P.filter (· ∈ S i)).card :=
        fun k => (le_csSup hb ⟨k, rfl⟩).trans hi.ge
      obtain ⟨b, hb⟩ := Finset.card_pos.1
        ((Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hj⟩⟩).trans_le (hmax j))
      obtain ⟨hbP, hbi⟩ := Finset.mem_filter.1 hb
      obtain ⟨l', hg, hc⟩ := ih (P.filter (· ∉ S i)) (Finset.filter_ssubset.2 ⟨b, hbP, by simpa using hbi⟩)
        fun a ha => hS a (Finset.mem_filter.1 ha).1
      refine ⟨i :: l', ⟨⟨b, hbP, hbi⟩, hmax, hg⟩, fun a ha => ?_⟩
      by_cases h : a ∈ S i
      · exact ⟨i, by simp, h⟩
      · obtain ⟨j, hj, hja⟩ := hc a (Finset.mem_filter.2 ⟨ha, h⟩)
        exact ⟨j, List.mem_cons_of_mem _ hj, hja⟩

/-! ## Which marginals determine a sum -/

section
open Finset
variable {ι κ : Type*} [DecidableEq ι]

def ind (S : Finset ι) : ι → Bool := fun i => decide (i ∈ S)

/-- The inclusion-exclusion coefficient of `f` at `T`. -/
def mob (f : (ι → Bool) → ℚ) (T : Finset ι) : ℚ := ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * f (ind S)

theorem sum_sign_insert {a : ι} {T : Finset ι} (ha : a ∉ T) (h : Finset ι → ℚ) :
    ∑ S ∈ (insert a T).powerset, (-1 : ℚ) ^ (insert a T \ S).card * h S =
      ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * (h (insert a S) - h S) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have : a ∉ S := fun h => ha (mem_powerset.1 hS h)
  rw [insert_sdiff_insert, sdiff_insert_of_notMem ha, insert_sdiff_of_notMem _ this,
    card_insert_of_notMem (by simp [ha]), pow_succ]
  ring

theorem mobius (U : Finset ι) : ∀ f : Finset ι → ℚ,
    ∑ T ∈ U.powerset, ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * f S = f U := by
  induction U using Finset.induction_on with
  | empty => intro f; simp
  | insert a U ha ih =>
    intro f
    rw [sum_powerset_insert ha, sum_congr rfl fun T hT => sum_sign_insert (fun h => ha (mem_powerset.1 hT h)) f,
      ih f, ih fun S => f (insert a S) - f S]
    ring

variable [Fintype ι]

theorem expansion (f : (ι → Bool) → ℚ) (ω : ι → Bool) : f ω = ∑ T, mob f T * if ∀ i ∈ T, ω i = true then 1 else 0 := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have h : (univ.filter fun T : Finset ι => ∀ i ∈ T, ω i = true) = (univ.filter fun i => ω i = true).powerset := by
    ext T; simp [subset_iff]
  have h' : ind (univ.filter fun i => ω i = true) = ω := by funext i; simp [ind]
  rw [h]
  unfold mob
  rw [mobius _ fun S => f (ind S), h']

def marg (w : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) : ℚ := ∑ ω, if (fun i : R => ω i) = v then w ω else 0

/-- Total weight against `g`, for `g` that depends only on `R`, is read off the marginal on `R`. -/
theorem sum_eq_of_marg {μ ν : (ι → Bool) → ℚ} {R : Finset ι} (h : marg μ R = marg ν R) (g : (R → Bool) → ℚ) :
    ∑ ω, μ ω * g (fun i => ω i) = ∑ ω, ν ω * g (fun i => ω i) := by
  have key (w : (ι → Bool) → ℚ) : ∑ ω, w ω * g (fun i => ω i) = ∑ v, marg w R v * g v := by
    simp_rw [marg, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp [ite_mul]
  rw [key, key, h]

/-- The signed weight whose integral is the coefficient at `T`. -/
def signed (T : Finset ι) (ω : ι → Bool) : ℚ := ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * if ω = ind S then 1 else 0

theorem sum_signed (T : Finset ι) (g : (ι → Bool) → ℚ) : ∑ ω, signed T ω * g ω = mob g T := by
  unfold signed mob
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

theorem marg_signed {T R : Finset ι} (h : ¬ T ⊆ R) (v : R → Bool) : marg (signed T) R v = 0 := by
  obtain ⟨a, haT, haR⟩ := not_subset.1 h
  have h1 : marg (signed T) R v = ∑ ω, signed T ω * (if (fun i : R => ω i) = v then 1 else 0) :=
    sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [h1, sum_signed, ← insert_erase haT, mob,
    sum_sign_insert (notMem_erase a T) fun S => if (fun i : R => ind S i) = v then (1 : ℚ) else 0]
  refine sum_eq_zero fun S _ => ?_
  have : (fun i : R => ind (insert a S) i) = fun i : R => ind S i := by
    funext i
    have : (i : ι) ≠ a := fun h => haR (h ▸ i.2)
    simp [ind, this]
  rw [this, sub_self, mul_zero]

theorem marginals_iff (f : (ι → Bool) → ℚ) (R : κ → Finset ι) (J : Set κ) :
    (∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → (∀ j ∈ J, marg μ (R j) = marg ν (R j)) →
      ∑ ω, μ ω * f ω = ∑ ω, ν ω * f ω) ↔ ∀ T, mob f T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  constructor
  · intro h T hc
    by_contra hn
    push Not at hn
    have hd (ω) : max (signed T ω) 0 - max (-signed T ω) 0 = signed T ω := by
      rcases le_total 0 (signed T ω) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    have := h (fun ω => max (signed T ω) 0) (fun ω => max (-signed T ω) 0) (fun _ => le_max_right _ _)
      (fun _ => le_max_right _ _) fun j hj => funext fun v => by
        refine sub_eq_zero.1 (Eq.trans ?_ (marg_signed (hn j hj) v))
        unfold marg
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun ω _ => ?_
        by_cases hv : (fun i : R j => ω i) = v
        · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, hd]
        · rw [ite_eq_right hv, ite_eq_right hv, ite_eq_right hv, sub_zero]
    refine hc ?_
    rw [← sum_signed, ← sub_eq_zero.2 this, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by rw [← sub_mul, hd]
  · intro h μ ν _ _ hr
    have ex (w : (ι → Bool) → ℚ) : ∑ ω, w ω * f ω =
        ∑ T, mob f T * ∑ ω, w ω * if ∀ i ∈ T, ω i = true then 1 else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      conv_lhs => rw [expansion f ω, mul_sum]
      exact sum_congr rfl fun T _ => by ring
    rw [ex, ex]
    refine sum_congr rfl fun T _ => ?_
    by_cases hc : mob f T = 0
    · simp [hc]
    · obtain ⟨j, hj, hT⟩ := h T hc
      congr 1
      have := sum_eq_of_marg (hr j hj) fun v => if ∀ i (hi : i ∈ T), v ⟨i, hT hi⟩ = true then 1 else 0
      simpa only using this
end

end Tools
