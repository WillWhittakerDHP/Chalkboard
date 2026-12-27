import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Which marginals of a weight on a cube fix its total against a function

Weights on `ι → Bool` are seen through sums over the points with a given restriction to `R j`.  The total of a weight
against `q` is fixed by these exactly when every `T` with a nonzero alternating coefficient of `q` lies in some `R j`.
-/

namespace B5
open Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The point with support `S`. -/
def pt (S : Finset ι) : ι → Bool := fun i => decide (i ∈ S)

/-- The coefficient of `q` at `T`. -/
def coef (q : (ι → Bool) → ℚ) (T : Finset ι) : ℚ := ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * q (pt S)

/-- The part of the weight `d` over the point `v` of the coordinates `R`. -/
def marg (d : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) : ℚ := ∑ ω, if (fun i : R => ω i) = v then d ω else 0

def ptEquiv : Finset ι ≃ (ι → Bool) where
  toFun := pt
  invFun ω := univ.filter fun i => ω i = true
  left_inv S := by ext; simp [pt]
  right_inv ω := by ext; simp [pt]

omit [Fintype ι] in
theorem sum_coef (q : (ι → Bool) → ℚ) (U : Finset ι) : ∑ T ∈ U.powerset, coef q T = q (pt U) := by
  have inner (S : Finset ι) (hS : S ⊆ U) : ∑ T ∈ Icc S U, (-1 : ℚ) ^ (T \ S).card = if S = U then 1 else 0 := by
    rw [Icc_eq_image_powerset hS, sum_image]
    · have h := congrArg (Int.cast : ℤ → ℚ) (sum_powerset_neg_one_pow_card (x := U \ S))
      push_cast at h
      have hSU : U \ S = ∅ ↔ S = U := by
        rw [sdiff_eq_empty_iff_subset]; exact ⟨hS.antisymm, fun h => h ▸ subset_rfl⟩
      rw [← if_congr hSU rfl rfl, ← h]
      refine sum_congr rfl fun W hW => ?_
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint]
      exact disjoint_of_subset_left (mem_powerset.1 hW) sdiff_disjoint
    · intro W hW W' hW' h
      have dis {W} (hW : W ∈ ((U \ S).powerset : Set (Finset ι))) : (S ∪ W) \ S = W := by
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint]
        exact disjoint_of_subset_left (mem_powerset.1 hW) sdiff_disjoint
      rw [← dis hW, ← dis hW']
      exact congrArg (· \ S) h
  simp only [coef]
  rw [sum_comm' (t' := U.powerset) (s' := fun S => Icc S U)
    (by simp only [mem_powerset, mem_Icc]; exact fun T S => ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩)]
  simp only [← sum_mul]
  rw [sum_congr rfl fun S hS => by rw [inner S (mem_powerset.1 hS)]]
  simp

theorem sum_eq_zero_of_marg {q d : (ι → Bool) → ℚ} (h : ∀ T, coef q T ≠ 0 → ∃ R, T ⊆ R ∧ marg d R = 0) :
    ∑ ω, d ω * q ω = 0 := by
  have up (T : Finset ι) (hT : coef q T ≠ 0) : ∑ S, (if T ⊆ S then d (pt S) else 0) = 0 := by
    obtain ⟨R, hR, hm⟩ := h T hT
    have : ∑ v : R → Bool, (if ∀ i : R, (i : ι) ∈ T → v i = true then marg d R v else 0) = 0 := by simp [hm]
    refine Eq.trans ?_ this
    simp only [marg, ← sum_filter (s := univ (α := R → Bool))]
    rw [sum_comm, ← ptEquiv.sum_comp]
    refine sum_congr rfl fun S _ => ?_
    simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
    refine if_congr ⟨fun h i hi => by simpa [ptEquiv, pt] using h hi, fun h i hi => ?_⟩ rfl rfl
    simpa [ptEquiv, pt] using h ⟨i, hR hi⟩ hi
  rw [← ptEquiv.sum_comp]
  calc ∑ S, d (pt S) * q (pt S) = ∑ S, ∑ T, coef q T * (if T ⊆ S then d (pt S) else 0) := by
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_coef q S, mul_sum, ← filter_subset_univ, sum_filter]
        refine sum_congr rfl fun T _ => ?_
        split_ifs <;> ring
    _ = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun T _ => ?_
        rw [← mul_sum]
        by_cases hT : coef q T = 0
        · rw [hT, zero_mul]
        · rw [up T hT, mul_zero]

/-- The alternating weight on the points below `T`. -/
def alt (T : Finset ι) (ω : ι → Bool) : ℚ :=
  if ptEquiv.symm ω ⊆ T then (-1) ^ (T \ ptEquiv.symm ω).card else 0

theorem sum_alt (q : (ι → Bool) → ℚ) (T : Finset ι) : ∑ ω, alt T ω * q ω = coef q T := by
  rw [← ptEquiv.sum_comp, coef, ← filter_subset_univ, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  simp only [alt, Equiv.symm_apply_apply, ite_mul, zero_mul]
  rfl

theorem marg_alt {T R : Finset ι} (h : ¬ T ⊆ R) : marg (alt T) R = 0 := by
  obtain ⟨i, hi, hiR⟩ := not_subset.1 h
  let φ : Finset ι ≃ Finset ι := Function.Involutive.toPerm (fun S => if i ∈ S then S.erase i else insert i S) fun S => by
    by_cases hS : i ∈ S <;> simp [hS]
  have hφ (S : Finset ι) : φ S = if i ∈ S then S.erase i else insert i S := rfl
  funext v
  have key : marg (alt T) R v = - marg (alt T) R v := by
    rw [marg]
    simp only [← ptEquiv.sum_comp]
    conv_lhs => rw [← φ.sum_comp]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun S _ => ?_
    have h1 : (fun j : R => ptEquiv (φ S) j) = fun j : R => ptEquiv S j := by
      funext j
      have : (j : ι) ≠ i := fun e => hiR (e ▸ j.2)
      by_cases hS : i ∈ S <;> simp [hφ, ptEquiv, pt, hS, this]
    have h2 : alt T (ptEquiv (φ S)) = - alt T (ptEquiv S) := by
      simp only [alt, Equiv.symm_apply_apply]
      by_cases hS : i ∈ S
      · have e : φ S = S.erase i := by simp [hφ, hS]
        have hs : S.erase i ⊆ T ↔ S ⊆ T := by rw [← subset_insert_iff, insert_eq_of_mem hi]
        have hc : T \ S.erase i = insert i (T \ S) := by
          ext j; by_cases hj : j = i <;> simp [hj, hi]
        rw [e]
        by_cases hT : S ⊆ T
        · rw [ite_eq_left (hs.2 hT), ite_eq_left hT, hc, card_insert_of_notMem (by simp [hS])]; ring
        · rw [ite_eq_right (mt hs.1 hT), ite_eq_right hT, neg_zero]
      · have e : φ S = insert i S := by simp [hφ, hS]
        have hs : insert i S ⊆ T ↔ S ⊆ T := by simp [insert_subset_iff, hi]
        have hc : T \ S = insert i (T \ insert i S) := by
          ext j; by_cases hj : j = i <;> simp [hj, hi, hS]
        rw [e]
        by_cases hT : S ⊆ T
        · rw [ite_eq_left (hs.2 hT), ite_eq_left hT, hc, card_insert_of_notMem (by simp)]; ring
        · rw [ite_eq_right (mt hs.1 hT), ite_eq_right hT, neg_zero]
    rw [h1, h2]
    split_ifs <;> simp
  simpa using (by linarith : marg (alt T) R v = 0)

theorem marg_sub (d e : (ι → Bool) → ℚ) (R : Finset ι) : marg (fun ω => d ω - e ω) R = marg d R - marg e R := by
  funext v
  simp only [marg, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- The marginals over `R j`, for `j ∈ J`, fix the total against `q` exactly when they cover its coefficients. -/
theorem marginals_fix_iff (R : κ → Finset ι) (J : Set κ) (q : (ι → Bool) → ℚ) :
    (∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → (∀ j ∈ J, marg μ (R j) = marg ν (R j)) →
      ∑ ω, μ ω * q ω = ∑ ω, ν ω * q ω) ↔ ∀ T, coef q T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  constructor
  · intro h T hT
    by_contra! hn
    have hd : alt T = fun ω => max (alt T ω) 0 - max (-alt T ω) 0 := by
      funext ω; rcases le_total 0 (alt T ω) with h0 | h0 <;> simp [h0]
    have := h (fun ω => max (alt T ω) 0) (fun ω => max (-alt T ω) 0) (fun _ => le_max_right _ _)
      (fun _ => le_max_right _ _) fun j hj => by
        rw [← sub_eq_zero, ← marg_sub, ← hd]; exact marg_alt (hn j hj)
    apply hT
    rw [← sum_alt, hd]
    simp only [sub_mul, sum_sub_distrib, this, sub_self]
  · intro h μ ν _ _ hr
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← sub_mul]
    refine sum_eq_zero_of_marg fun T hT => ?_
    obtain ⟨j, hj, hT⟩ := h T hT
    exact ⟨R j, hT, by rw [marg_sub, hr j hj, sub_self]⟩

end B5
