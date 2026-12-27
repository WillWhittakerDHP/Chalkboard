import Mathlib
set_option autoImplicit false

/-! # Stage 1. Telling apart.
The primitive is a relation: which pairs of situations are told apart.  A question is a relation of the same kind,
read as a demand.  No answers occur. -/
namespace Rival

/-- Which pairs of situations are told apart; also, which pairs a question demands be told apart. -/
abbrev Dist (S : Type*) := S → S → Prop

section Algebra
variable {S R O A B ι : Type*}

/-- What a reading with one outcome per situation tells apart. -/
def seen (r : S → R) : Dist S := fun x y => r x ≠ r y
/-- What a reading with several outcomes, or none, is sure to tell apart: no outcome is common. -/
def heard (P : S → O → Prop) : Dist S := fun x y => ∀ o, P x o → ¬ P y o
/-- Either of two sources. -/
def pool (T U : Dist S) : Dist S := fun x y => T x y ∨ U x y
/-- Any source in `J`. -/
def anyOf (T : ι → Dist S) (J : Set ι) : Dist S := fun x y => ∃ i ∈ J, T i x y
/-- Among the live situations `Γ`, whatever `D` demands, `T` supplies. -/
def Meets (Γ : Set S) (T D : Dist S) : Prop := ∀ x ∈ Γ, ∀ y ∈ Γ, D x y → T x y
/-- Nothing remains in demand. -/
def Quiet (Γ : Set S) (D : Dist S) : Prop := ∀ x ∈ Γ, ∀ y ∈ Γ, ¬ D x y

theorem Quiet.mono {Γ Δ : Set S} {D : Dist S} (h : Quiet Γ D) (i : Δ ⊆ Γ) : Quiet Δ D :=
  fun x hx y hy => h x (i hx) y (i hy)

theorem meets_congr {Γ : Set S} {T U D : Dist S} (h : ∀ x ∈ Γ, ∀ y ∈ Γ, (T x y ↔ U x y)) :
    Meets Γ T D ↔ Meets Γ U D :=
  forall₄_congr fun x hx y hy => imp_congr_right fun _ => h x hx y hy

/-- What one source leaves over is the demand on the other. -/
theorem meets_pool_iff {Γ : Set S} {T U D : Dist S} :
    Meets Γ (pool T U) D ↔ Meets Γ U fun x y => D x y ∧ ¬ T x y :=
  ⟨fun h x hx y hy d => (h x hx y hy d.1).resolve_left d.2,
   fun h x hx y hy d => or_iff_not_imp_left.2 fun t => h x hx y hy ⟨d, t⟩⟩

theorem meets_pool_seen_iff {Γ : Set S} {s : S → B} {U D : Dist S} :
    Meets Γ (pool (seen s) U) D ↔ ∀ b, Meets {m | m ∈ Γ ∧ s m = b} U D := by
  rw [meets_pool_iff]
  constructor
  · rintro h b x ⟨hx, rfl⟩ y ⟨hy, e⟩ d; exact h x hx y hy ⟨d, fun k => k e.symm⟩
  · rintro h x hx y hy ⟨d, e⟩; exact h (s x) x ⟨hx, rfl⟩ y ⟨hy, (not_not.1 e).symm⟩ d

/-- A reading with any number of outcomes meets a demand iff every outcome leaves it quiet. -/
theorem meets_heard_iff {Γ : Set S} {P : S → O → Prop} {D : Dist S} :
    Meets Γ (heard P) D ↔ ∀ o, Quiet {w | w ∈ Γ ∧ P w o} D :=
  ⟨fun h o x hx y hy d => h x hx.1 y hy.1 d o hx.2 hy.2,
   fun h x hx y hy d o p q => h o x ⟨hx, p⟩ y ⟨hy, q⟩ d⟩

theorem heard_graph (o : S → R) : heard (fun w c => o w = c) = seen o := by
  ext x y; exact ⟨fun h e => h _ rfl e.symm, fun h c a b => h (a.trans b.symm)⟩

theorem meets_seen_iff {Γ : Set S} {s : S → B} {D : Dist S} :
    Meets Γ (seen s) D ↔ ∀ b, Quiet {m | m ∈ Γ ∧ s m = b} D := by
  rw [← heard_graph]; exact meets_heard_iff

theorem heard_beside (s : S → B) (P : S → O → Prop) :
    heard (fun m (bc : B × O) => s m = bc.1 ∧ P m bc.2) = pool (seen s) (heard P) := by
  ext x y
  constructor
  · intro h; by_contra k
    simp only [pool, not_or, seen, heard, not_not, not_forall] at k
    obtain ⟨e, o, a, b⟩ := k
    exact h (s x, o) ⟨rfl, a⟩ ⟨e.symm, b⟩
  · rintro (h | h) ⟨b, c⟩ ⟨a, p⟩ ⟨a', p'⟩
    · exact h (a.trans a'.symm)
    · exact h c p p'

/-- If silence is itself noticed, two situations are told apart only if they are not both silent. -/
theorem heard_silence (P : S → O → Prop) :
    heard (fun w (c : Option O) => c.elim (∀ o, ¬ P w o) (P w)) =
      fun x y => heard P x y ∧ ¬ ((∀ o, ¬ P x o) ∧ ∀ o, ¬ P y o) := by
  ext x y
  constructor
  · exact fun h => ⟨fun o => h (some o), fun k => h none k.1 k.2⟩
  · rintro ⟨h, k⟩ (_ | o) a b
    · exact k ⟨a, b⟩
    · exact h o a b

theorem meets_seen_pair {Γ : Set S} (s : S → B) (o : S → O) (D : Dist S) :
    Meets Γ (seen fun m => (s m, o m)) D ↔ Meets Γ (pool (seen s) (seen o)) D :=
  meets_congr fun x _ y _ => by simp only [seen, pool, ne_eq, Prod.mk.injEq, not_and_or]

/-- Supply seen through the parts it leaves undivided. -/
theorem meets_iff_quiet {Γ : Set S} {T D : Dist S} (hr : ∀ x, ¬ T x x) (hs : ∀ x y, T x y → T y x) :
    Meets Γ T D ↔ ∀ Δ ⊆ Γ, Quiet Δ T → Quiet Δ D := by
  refine ⟨fun h Δ i q x hx y hy d => q x hx y hy (h x (i hx) y (i hy) d), fun h x hx y hy d => ?_⟩
  by_contra t
  refine h {x, y} (by rintro z (rfl | rfl) <;> assumption) ?_ x (by simp) y (by simp) d
  rintro a (rfl | rfl) b (rfl | rfl)
  exacts [hr _, t, fun k => t (hs _ _ k), hr _]

/-- For a single-valued question, quiet means constant. -/
theorem quiet_iff_const [Nonempty A] {Γ : Set S} {f : S → A} : Quiet Γ (seen f) ↔ ∃ a, ∀ w ∈ Γ, f w = a := by
  constructor
  · intro h
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary A, by simp⟩
    · exact ⟨f x, fun y hy => not_not.1 (h y hy x hx)⟩
  · rintro ⟨a, h⟩ x hx y hy; exact not_not.2 ((h x hx).trans (h y hy).symm)

/-! ### What demands for distinctions cannot say -/

/-- A condition on groups of situations is a demand for distinctions iff it is decided two at a time. -/
theorem demand_iff_pairs (I : Set (Set S)) :
    (∃ D : Dist S, ∀ Γ, Γ ∈ I ↔ Quiet Γ D) ↔ ∀ Γ, Γ ∈ I ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set S) ∈ I := by
  constructor
  · rintro ⟨D, h⟩ Γ
    simp only [h]
    refine ⟨fun q x hx y hy => q.mono (by rintro z (rfl | rfl) <;> assumption),
      fun q x hx y hy => q x hx y hy x (by simp) y (by simp)⟩
  · refine fun h => ⟨fun x y => ({x, y} : Set S) ∉ I, fun Γ => (h Γ).trans ?_⟩
    simp only [Quiet, not_not]

/-- "Name one of the three that is not the case" is no demand for distinctions. -/
theorem triple_not_demand : ¬ ∃ D : Dist (Fin 3), ∀ Γ, (∃ a, ∀ w ∈ Γ, a ≠ w) ↔ Quiet Γ D := by
  intro h
  have := ((demand_iff_pairs {Γ : Set (Fin 3) | ∃ a, ∀ w ∈ Γ, a ≠ w}).1 h Set.univ).2 fun x _ y _ => by
    have : ∀ x y : Fin 3, ∃ a, a ≠ x ∧ a ≠ y := by decide
    obtain ⟨a, h1, h2⟩ := this x y
    exact ⟨a, by rintro w (rfl | rfl) <;> assumption⟩
  obtain ⟨a, h⟩ := this
  exact h a trivial rfl

/-! ### Families of undisturbing sources -/

/-- A largest insufficient collection is the set of sources blind to one demanded pair. -/
theorem maximal_blind {T : ι → Dist S} {Γ : Set S} {D : Dist S} {M : Set ι}
    (h : Maximal (fun J => ¬ Meets Γ (anyOf T J) D) M) :
    ∃ x ∈ Γ, ∃ y ∈ Γ, D x y ∧ M = {i | ¬ T i x y} := by
  have h1 := h.1
  simp only [Meets, not_forall] at h1
  obtain ⟨x, hx, y, hy, d, n⟩ := h1
  have hM : M ⊆ {i | ¬ T i x y} := fun i hi t => n ⟨i, hi, t⟩
  exact ⟨x, hx, y, hy, d, hM.antisymm (h.2 (fun k => by obtain ⟨i, a, b⟩ := k x hx y hy d; exact a b) hM)⟩

end Algebra

/-- Every monotone condition on collections of sources is the sufficiency of readings for a yes–no question. -/
theorem upper_iff {ι : Type} (F : Set (Set ι)) : IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : ι → X → O),
    ∀ B, B ∈ F ↔ Meets Set.univ (anyOf (fun i => seen (t i)) B) (seen q) := by
  classical
  constructor
  · intro hF
    refine ⟨{M : Set ι // M ∉ F} × Bool, Option Bool, Prod.snd, fun i x => if i ∈ x.1.1 then none else some x.2,
      fun B => ⟨?_, fun h => by_contra fun hB => ?_⟩⟩
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨N, hN⟩, c⟩ - (hbc : b ≠ c)
      obtain ⟨i, hi, hn⟩ := Set.not_subset.1 fun k => hM (hF k hB)
      refine ⟨i, hi, ?_⟩
      by_cases k : i ∈ N <;> simp [seen, hn, k, hbc]
    · obtain ⟨i, hi, k⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp [seen])
      exact k (by simp [hi])
  · rintro ⟨X, O, q, t, h⟩ B C hBC hB
    rw [h] at hB ⊢
    exact fun x hx y hy d => (hB x hx y hy d).imp fun i k => ⟨hBC k.1, k.2⟩

/-- Asking whether one is nowhere, with the parts of a cover as tests. -/
theorem nowhere_iff_cover {U ι : Type*} (C : ι → Set U) (B : Set ι) :
    Meets Set.univ (anyOf (fun j => seen fun x : Option U => ∃ u, x = some u ∧ u ∈ C j) B) (seen Option.isNone) ↔
      ∀ u, ∃ j ∈ B, u ∈ C j := by
  constructor
  · intro h u
    obtain ⟨j, hj, k⟩ := h (some u) trivial none trivial (by simp [seen])
    exact ⟨j, hj, by simpa [seen] using k⟩
  · rintro h (_ | u) - (_ | v) - d
    · simp [seen] at d
    · obtain ⟨j, hj, k⟩ := h v; exact ⟨j, hj, by simp [seen, k]⟩
    · obtain ⟨j, hj, k⟩ := h u; exact ⟨j, hj, by simp [seen, k]⟩
    · simp [seen] at d

/-! ### Collecting demanded pairs one source at a time -/
section Greedy
variable {α ι : Type*}

open Classical in
/-- Each source taken supplies as many of the outstanding items as any other would, and at least one. -/
def Greedy (C : ι → Set α) : Finset α → List ι → Prop
  | _, [] => True
  | P, i :: l => (∃ a ∈ P, a ∈ C i) ∧ (∀ j, (P.filter (· ∈ C j)).card ≤ (P.filter (· ∈ C i)).card) ∧
      Greedy C (P.filter (· ∉ C i)) l

theorem Greedy.length_le {C : ι → Set α} {B : Finset ι} {l : List ι} : ∀ {P : Finset α}, Greedy C P l →
    (∀ a ∈ P, ∃ j ∈ B, a ∈ C j) → (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card := by
  classical
  induction l with
  | nil =>
    intro P _ _
    have := Real.log_natCast_nonneg P.card
    simp only [List.length_nil, Nat.cast_zero]; positivity
  | cons i l ih =>
    intro P ⟨⟨a, ha, hai⟩, hmax, hl⟩ hB
    have hle : P.card ≤ B.card * (P.filter (· ∈ C i)).card := by
      calc P.card ≤ (B.biUnion fun j => P.filter (· ∈ C j)).card := Finset.card_le_card fun x hx => by
            obtain ⟨j, hj, h⟩ := hB x hx
            exact Finset.mem_biUnion.2 ⟨j, hj, by simp [hx, h]⟩
        _ ≤ ∑ j ∈ B, (P.filter (· ∈ C j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ B, (P.filter (· ∈ C i)).card := Finset.sum_le_sum fun j _ => hmax j
        _ = _ := by simp
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ C i)
    have hP : 0 < P.card := Finset.card_pos.2 ⟨a, ha⟩
    have hk : 0 < B.card := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hle; omega
    have hlogP := Real.log_natCast_nonneg P.card
    have hk1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hk
    set P' := P.filter (· ∉ C i) with hP'
    have h' := ih hl fun x hx => hB x (Finset.mem_filter.1 hx).1
    rw [List.length_cons]; push_cast
    rcases Nat.eq_zero_or_pos P'.card with h0 | h0
    · cases l with
      | nil => simp only [List.length_nil, Nat.cast_zero]; nlinarith
      | cons j l => exact absurd hl.1 (by rw [Finset.card_eq_zero.1 h0]; simp)
    · have h0' : (0 : ℝ) < P'.card := by exact_mod_cast h0
      have hPr : (0 : ℝ) < P.card := by exact_mod_cast hP
      have hkr : (0 : ℝ) < B.card := by exact_mod_cast hk
      have hle' : (P.card : ℝ) ≤ B.card * (P.card - P'.card) := by
        have : ((P.filter (· ∈ C i)).card : ℝ) = P.card - P'.card := by rw [← hsum]; push_cast; ring
        rw [← this]; exact_mod_cast hle
      have hr : Real.log (P'.card / P.card) ≤ P'.card / P.card - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div h0'.ne' hPr.ne'] at hr
      have : (P'.card / P.card - 1 : ℝ) * B.card ≤ -1 := by
        rw [div_sub_one hPr.ne', div_mul_eq_mul_div, div_le_iff₀ hPr]; linarith
      have := mul_le_mul_of_nonneg_right hr hkr.le
      nlinarith

theorem Greedy.extend {C : ι → Set α} {l : List ι} : ∀ {P : Finset α}, Greedy C P l → (∀ a ∈ P, ∃ j, a ∈ C j) →
    ∃ l', Greedy C P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ C j := by
  classical
  induction l with
  | cons i l ih =>
    intro P ⟨h1, h2, h3⟩ hJ
    obtain ⟨l', h, k⟩ := ih h3 fun a ha => hJ a (Finset.mem_filter.1 ha).1
    refine ⟨l', ⟨h1, h2, h⟩, fun a ha => ?_⟩
    by_cases c : a ∈ C i
    · exact ⟨i, by simp, c⟩
    · obtain ⟨j, hj, hc⟩ := k a (by simp [ha, c]); exact ⟨j, List.mem_cons_of_mem _ hj, hc⟩
  | nil =>
    intro P _
    induction hn : P.card using Nat.strong_induction_on generalizing P with
    | _ n ih =>
    intro hJ
    rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], trivial, by simp⟩
    obtain ⟨j0, hj0⟩ := hJ a ha
    have hfin : (Set.range fun j => (P.filter (· ∈ C j)).card).Finite :=
      (Set.finite_Iic P.card).subset (by rintro _ ⟨j, rfl⟩; exact Finset.card_filter_le _ _)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.exists_max_image _ id hfin ⟨_, j0, rfl⟩
    have hi' : ∀ j, (P.filter (· ∈ C j)).card ≤ (P.filter (· ∈ C i)).card := fun j => hi _ ⟨j, rfl⟩
    have hpos : 0 < (P.filter (· ∈ C i)).card :=
      (Finset.card_pos.2 ⟨a, by simp [ha, hj0]⟩).trans_le (hi' j0)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
    have hb := Finset.mem_filter.1 hb
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ C i)
    obtain ⟨l', h, k⟩ := ih _ (by omega) (P := P.filter (· ∉ C i)) trivial rfl
      fun a ha => hJ a (Finset.mem_filter.1 ha).1
    refine ⟨i :: l', ⟨⟨b, hb.1, hb.2⟩, hi', h⟩, fun a ha => ?_⟩
    by_cases c : a ∈ C i
    · exact ⟨i, by simp, c⟩
    · obtain ⟨j, hj, hc⟩ := k a (by simp [ha, c]); exact ⟨j, List.mem_cons_of_mem _ hj, hc⟩

end Greedy

/-! ### Weighted situations: which partial counts tell apart what a yes–no question needs -/
section Counts
variable {ι κ : Type*} [DecidableEq ι]

/-- The alternating difference of `g` over the subsets of `T`. -/
def diff (g : Finset ι → ℚ) (T : Finset ι) : ℚ := ∑ S ∈ T.powerset, (-1) ^ (T \ S).card * g S

theorem diff_insert (g : Finset ι → ℚ) {a : ι} {T : Finset ι} (h : a ∉ T) :
    diff g (insert a T) = diff (fun S => g (insert a S)) T - diff g T := by
  unfold diff
  rw [Finset.sum_powerset_insert h, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun S hS => ?_
  · have hS := Finset.mem_powerset.1 hS
    congr 3
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨rfl | h1, h2, h3⟩; exacts [absurd rfl h2, ⟨h1, h3⟩]
    · rintro ⟨h1, h3⟩; exact ⟨.inr h1, fun e => h (e ▸ h1), h3⟩
  · have hS := Finset.mem_powerset.1 hS
    rw [Finset.insert_sdiff_of_notMem _ fun k => h (hS k), Finset.card_insert_of_notMem (by simp [h]), pow_succ]; ring

theorem sum_diff (U : Finset ι) : ∀ g : Finset ι → ℚ, ∑ T ∈ U.powerset, diff g T = g U := by
  induction U using Finset.induction_on with
  | empty => intro g; simp [diff]
  | insert a U h ih =>
    intro g
    rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib, ← ih fun S => g (insert a S)]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [diff_insert g fun k => h (Finset.mem_powerset.1 hT k)]; ring

variable [Fintype ι]

/-- The weight of the subsets `U` whose trace on `R` is `V`. -/
def share (w : Finset ι → ℚ) (R V : Finset ι) : ℚ := ∑ U, if U ∩ R = V then w U else 0

theorem weigh_eq (w g : Finset ι → ℚ) :
    ∑ U, w U * g U = ∑ T, diff g T * ∑ U, if T ⊆ U then w U else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← sum_diff U g, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ⊆ U)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun T => ¬ T ⊆ U) fun T hT => by
    simp [(Finset.mem_filter.1 hT).2], add_zero]
  refine Finset.sum_congr (by ext; simp) fun T hT => ?_
  rw [ite_eq_left (Finset.mem_filter.1 hT).2]; ring

theorem above_eq (w : Finset ι → ℚ) {T R : Finset ι} (h : T ⊆ R) :
    (∑ U, if T ⊆ U then w U else 0) = ∑ V, if T ⊆ V then share w R V else 0 := by
  simp only [share, ← Finset.sum_filter]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (T ⊆ ·)) (s' := fun U => {U ∩ R})]
  · simp
  · intro V U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1.trans Finset.inter_subset_left⟩
    · rintro ⟨rfl, h1⟩; exact ⟨Finset.subset_inter h1 h, rfl⟩

/-- Nonnegative weights: the traces on the sets `R j` tell apart whatever totals `∑ w·g` tell apart iff every `T`
with a nonzero alternating difference lies in one of them. -/
theorem shares_meet_iff (R : κ → Finset ι) (g : Finset ι → ℚ) (J : Set κ) :
    Meets {w : Finset ι → ℚ | ∀ U, 0 ≤ w U} (anyOf (fun j => seen fun w => share w (R j)) J)
        (seen fun w => ∑ U, w U * g U) ↔ ∀ T, diff g T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  constructor
  · intro h T hT
    by_contra hn
    push Not at hn
    let v : Finset ι → ℚ := fun U => if U ⊆ T then (-1) ^ (T \ U).card else 0
    have hv : ∀ U, 0 ≤ 1 + v U := by
      intro U; simp only [v]; split_ifs
      · rcases neg_one_pow_eq_or ℚ (T \ U).card with e | e <;> rw [e] <;> norm_num
      · norm_num
    have hd : ∑ U, (1 + v U) * g U ≠ ∑ U, (1 : ℚ) * g U := by
      simp only [add_mul, Finset.sum_add_distrib, ne_eq, add_eq_left]
      have : ∑ U, v U * g U = diff g T := by
        simp only [v, ite_mul, zero_mul, diff, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      rw [this]; exact hT
    obtain ⟨j, hj, k⟩ := h (fun U => 1 + v U) hv (fun _ => 1) (fun _ => zero_le_one) hd
    obtain ⟨i, hi, hiR⟩ := Finset.not_subset.1 (hn j hj)
    refine k (funext fun V => ?_)
    have key : ∑ U, (if U ∩ R j = V then v U else 0) = 0 := by
      let e : Finset ι ≃ Finset ι := Function.Involutive.toPerm (fun U => if i ∈ U then U.erase i else insert i U)
        fun U => by by_cases c : i ∈ U <;> simp [c]
      have he : ∀ U, (if e U ∩ R j = V then v (e U) else 0) = -(if U ∩ R j = V then v U else 0) := by
        have ins : ∀ U, i ∉ U → (if insert i U ∩ R j = V then v (insert i U) else 0) =
            -(if U ∩ R j = V then v U else 0) := by
          intro U c
          rw [Finset.insert_inter_of_notMem hiR]
          split_ifs
          · simp only [v, Finset.insert_subset_iff, hi, true_and]
            split_ifs with s
            · have : T \ U = insert i (T \ insert i U) := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
                by_cases hx : x = i
                · subst hx; simp [hi, c]
                · simp [hx]
              rw [this, Finset.card_insert_of_notMem (by simp), pow_succ]; ring
            · simp
          · simp
        intro U
        by_cases c : i ∈ U
        · have h1 : e U = U.erase i := by change (if i ∈ U then _ else _) = _; simp [c]
          have h2 := ins (U.erase i) (by simp)
          rw [Finset.insert_erase c] at h2; rw [h1, h2, neg_neg]
        · have h1 : e U = insert i U := by change (if i ∈ U then _ else _) = _; simp [c]
          rw [h1, ins U c]
      have := Equiv.sum_comp e fun U => if U ∩ R j = V then v U else 0
      simp only [he, Finset.sum_neg_distrib] at this
      linarith
    have : ∀ U, (if U ∩ R j = V then 1 + v U else 0) =
        (if U ∩ R j = V then (1 : ℚ) else 0) + if U ∩ R j = V then v U else 0 := fun U => by split_ifs <;> simp
    simp only [share, this, Finset.sum_add_distrib, key, add_zero]
  · intro h w _ w' _ d
    by_contra hn
    refine d ?_
    change ∑ U, w U * g U = ∑ U, w' U * g U
    rw [weigh_eq w g, weigh_eq w' g]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : diff g T = 0
    · simp [hT]
    obtain ⟨j, hj, hs⟩ := h T hT
    have : share w (R j) = share w' (R j) := not_not.1 fun k => hn ⟨j, hj, k⟩
    rw [above_eq w hs, above_eq w' hs, this]

end Counts
end Rival
