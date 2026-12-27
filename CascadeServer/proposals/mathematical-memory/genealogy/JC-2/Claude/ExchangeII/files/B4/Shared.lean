import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Order.Minimal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Lemmas that the sample proves repeatedly

Mathlib only: no Cascade definition occurs here.

* `const_iff`, `cells_const_iff`: "one value on each cell" is "equal values on each linked pair".
* `mem_iff_forall_minimal`, `minimal_nonconst_iff`: failure through smallest failures.
* `exists_short`, `exists_list_forall`, `exists_reset`: short lists of operations.
* `greedy_step`: one step of a greedy cover.
-/

set_option autoImplicit false
namespace B4

section Constancy
variable {X A O : Type*} {f : X → A} {S Γ : Set X}

theorem const_iff_of_nonempty (hS : S.Nonempty) :
    (∃ a, ∀ x ∈ S, f x = a) ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y :=
  ⟨fun ⟨_, h⟩ x hx y hy => (h x hx).trans (h y hy).symm, fun h => ⟨f hS.some, fun x hx => h x hx _ hS.some_mem⟩⟩

theorem const_iff [Nonempty A] : (∃ a, ∀ x ∈ S, f x = a) ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  · exact const_iff_of_nonempty hS

/-- One value on each cell of a relational reading is one value on each pair with a possible reading in common. -/
theorem cells_const_iff [Nonempty A] {P : X → O → Prop} : (∀ o, ∃ a, ∀ x, x ∈ Γ ∧ P x o → f x = a) ↔
    ∀ o, ∀ x ∈ Γ, ∀ y ∈ Γ, P x o → P y o → f x = f y :=
  forall_congr' fun o => (const_iff (S := {x | x ∈ Γ ∧ P x o})).trans
    ⟨fun h x hx y hy hp hq => h x ⟨hx, hp⟩ y ⟨hy, hq⟩, fun h x hx y hy => h x hx.1 y hy.1 hx.2 hy.2⟩

/-- For a family closed under subsets, in which every failure below `Γ` contains a smallest one. -/
theorem mem_iff_forall_minimal {I : Set (Set X)} (hI : IsLowerSet I) {T : Set X}
    (h : T ∉ I → ∃ S ⊆ T, S ∉ I ∧ ∀ S', S' ⊂ S → S' ∈ I) :
    T ∈ I ↔ ∀ S ⊆ T, ¬ (S ∉ I ∧ ∀ S', S' ⊂ S → S' ∈ I) :=
  ⟨fun hT _ hS h => h.1 (hI hS hT), fun hT => by_contra fun hn => let ⟨S, hS, hm⟩ := h hn; hT S hS hm⟩

theorem minimal_nonconst_iff [Nonempty A] :
    ((¬ ∃ a, ∀ x ∈ S, f x = a) ∧ ∀ T, T ⊂ S → ∃ a, ∀ x ∈ T, f x = a) ↔ ∃ x y, f x ≠ f y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hn, hmin⟩
    rw [const_iff] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    refine ⟨x, y, hxy, by_contra fun hne => hxy ?_⟩
    have := hmin {x, y} (LE.le.ssubset_of_ne (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) (Ne.symm hne))
    exact const_iff.1 this x (by simp) y (by simp)
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨fun ⟨a, h⟩ => hxy ((h x (by simp)).trans (h y (by simp)).symm), fun T hT => const_iff.2 ?_⟩
    intro a ha b hb
    by_contra hab
    refine hT.2 ?_
    obtain rfl | rfl := hT.1 ha <;> obtain rfl | rfl := hT.1 hb
    exacts [(hab rfl).elim, Set.insert_subset ha (Set.singleton_subset_iff.2 hb),
      Set.insert_subset hb (Set.singleton_subset_iff.2 ha), (hab rfl).elim]
end Constancy

/-! ## Short lists of operations -/
section Lists
variable {S T E : Type*} (step : E → S → S)

/-- The position after the operations of `w`, in order. -/
abbrev act (w : List E) (s : S) : S := w.foldl (fun z e => step e z) s

variable {step} {C good : Set S} {φ : S → T}

theorem act_append (w v : List E) (s : S) : act step (w ++ v) s = act step v (act step w s) := List.foldl_append ..

theorem act_mem (hC : ∀ e, ∀ s ∈ C, step e s ∈ C) (w : List E) {s : S} (hs : s ∈ C) : act step w s ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons e w ih => exact ih (hC e s hs)

/-- **A shortest list does not repeat a position.** `φ` says which positions count as the same. -/
theorem exists_short (hC : ∀ e, ∀ s ∈ C, step e s ∈ C)
    (hφ : ∀ s s', φ s = φ s' → ∀ w, act step w s ∈ good → act step w s' ∈ good)
    (hfin : (φ '' (C \ good)).Finite) {s : S} (hs : s ∈ C) (h : ∃ w, act step w s ∈ good) :
    ∃ w : List E, w.length ≤ (φ '' (C \ good)).ncard ∧ act step w s ∈ good := by
  classical
  have h' : ∃ n, ∃ w : List E, w.length = n ∧ act step w s ∈ good := h.elim fun w hw => ⟨_, w, rfl, hw⟩
  obtain ⟨w, hl, hw⟩ := Nat.find_spec h'
  have hmin (u : List E) (hu : act step u s ∈ good) : w.length ≤ u.length := hl ▸ Nat.find_min' h' ⟨u, rfl, hu⟩
  refine ⟨w, ?_, hw⟩
  let g (i : Fin w.length) : T := φ (act step (w.take i) s)
  have inj : Function.Injective g := by
    suffices key : ∀ i j : Fin w.length, i < j → g i ≠ g j from fun i j hg => by
      rcases lt_trichotomy i j with h | h | h
      exacts [(key i j h hg).elim, h, (key j i h hg.symm).elim]
    intro i j hij hg
    have := hmin (w.take i ++ w.drop j) (by
      rw [act_append]
      exact hφ _ _ hg.symm _ (by rwa [← act_append, List.take_append_drop]))
    simp only [List.length_append, List.length_take, List.length_drop] at this
    have := j.2
    have : (i : ℕ) < j := hij
    omega
  have hr : Set.range g ⊆ φ '' (C \ good) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨_, ⟨act_mem hC _ hs, fun hg => ?_⟩, rfl⟩
    have := hmin _ hg
    simp only [List.length_take] at this
    omega
  have := Set.ncard_le_ncard hr hfin
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at this

/-- **One list for all.** If good positions stay good and every position of `C` can be made good, one list makes all
of them good, with the square of the number of kinds of position that are not good. -/
theorem exists_list_forall (hC : ∀ e, ∀ s ∈ C, step e s ∈ C) (hg : ∀ e, ∀ s ∈ good, step e s ∈ good)
    (hφ : ∀ s s', φ s = φ s' → ∀ w, act step w s ∈ good → act step w s' ∈ good)
    (hfin : (φ '' (C \ good)).Finite) (h : ∀ s ∈ C, ∃ w, act step w s ∈ good) :
    ∃ w : List E, w.length ≤ (φ '' (C \ good)).ncard * (φ '' (C \ good)).ncard ∧ ∀ s ∈ C, act step w s ∈ good := by
  classical
  suffices H : ∀ K : Finset T, ∃ w : List E, w.length ≤ K.card * (φ '' (C \ good)).ncard ∧
      ∀ s ∈ C, φ s ∈ K → act step w s ∈ good by
    obtain ⟨w, hl, hw⟩ := H hfin.toFinset
    refine ⟨w, by rwa [← Set.ncard_eq_toFinset_card _ hfin] at hl, fun s hs => ?_⟩
    by_cases hsg : s ∈ good
    · exact act_mem hg w hsg
    · exact hw s hs (hfin.mem_toFinset.2 ⟨s, ⟨hs, hsg⟩, rfl⟩)
  intro K
  induction K using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert k K hk ih =>
    obtain ⟨w, hl, hw⟩ := ih
    by_cases hx : ∃ s ∈ C, φ s = k
    · obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨v, hv, hgv⟩ := exists_short hC hφ hfin (act_mem hC w hs) (h _ (act_mem hC w hs))
      refine ⟨w ++ v, ?_, fun s' hs' hK => ?_⟩
      · rw [List.length_append, Finset.card_insert_of_notMem hk, add_mul, one_mul]
        exact add_le_add hl hv
      · obtain he | hK := Finset.mem_insert.1 hK
        · exact hφ _ _ he.symm _ (by rwa [act_append])
        · rw [act_append]; exact act_mem hg v (hw s' hs' hK)
    · exact ⟨w, hl.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_insert ..))),
        fun s hs hK => (Finset.mem_insert.1 hK).elim (fun he => (hx ⟨s, hs, he⟩).elim) (hw s hs)⟩

theorem ncard_unordered_le {X : Type*} {F : Set X} (hF : F.Finite) {B : Set (Sym2 X)}
    (hB : ∀ z ∈ B, ¬ z.IsDiag ∧ ∀ x ∈ z, x ∈ F) : B.Finite ∧ B.ncard ≤ F.ncard.choose 2 := by
  classical
  have hsub : B ⊆ ↑(hF.toFinset.sym2.filter fun z => ¬ z.IsDiag) := fun z hz => by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_sym2_iff, Set.Finite.mem_toFinset]
    exact ⟨(hB z hz).2, (hB z hz).1⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hF]
  have h1 := Finset.card_sym2 hF.toFinset
  have h2 : (hF.toFinset.sym2.filter fun z => z.IsDiag).card = hF.toFinset.card := by
    rw [← Finset.card_image_of_injective hF.toFinset (f := Sym2.diag) Sym2.diag_injective]
    congr 1
    ext z
    induction z with | _ x y =>
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Finset.mem_image, Sym2.diag, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hx, -⟩, rfl⟩; exact ⟨x, hx, by simp⟩
    · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨⟨ha, ha⟩, rfl⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := hF.toFinset.sym2) fun z => z.IsDiag
  have h4 (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
  rw [h4] at h1
  omega

/-- **Collapse.** If every two of finitely many positions can be brought together, one list brings all together, within
`n - 1` times the number of unordered pairs. -/
theorem exists_reset [Finite S] (h : ∀ s s', ∃ w, act step w s = act step w s') :
    ∃ w : List E, w.length ≤ (Nat.card S - 1) * (Nat.card S).choose 2 ∧ ∀ s s', act step w s = act step w s' := by
  classical
  let st : E → S × S → S × S := fun e p => (step e p.1, step e p.2)
  have hst (w : List E) (p : S × S) : act st w p = (act step w p.1, act step w p.2) := by
    induction w generalizing p with
    | nil => rfl
    | cons e w ih => exact ih _
  obtain ⟨hfin, hcard⟩ := ncard_unordered_le (F := (Set.univ : Set S)) Set.finite_univ
    (B := (fun p : S × S => s(p.1, p.2)) '' (Set.univ \ {p | p.1 = p.2})) (by
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩; exact ⟨fun h => hp (by simpa using h), fun _ _ => trivial⟩)
  rw [Set.ncard_univ] at hcard
  have two (s s' : S) : ∃ w : List E, w.length ≤ (Nat.card S).choose 2 ∧ act step w s = act step w s' := by
    obtain ⟨w, hl, hw⟩ := exists_short (step := st) (C := Set.univ) (good := {p | p.1 = p.2})
      (φ := fun p => s(p.1, p.2)) (fun _ _ _ => trivial) (fun p q hpq w hp => by
        simp only [hst, Set.mem_ofPred_eq] at hp ⊢
        obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hpq
        · rw [← h1, ← h2, hp]
        · rw [← h1, ← h2, hp]) hfin (s := (s, s')) trivial ((h s s').imp fun w hw => by simpa [hst] using hw)
    exact ⟨w, hl.trans hcard, by simpa [hst] using hw⟩
  have key : ∀ k, ∃ w : List E, w.length ≤ k * (Nat.card S).choose 2 ∧
      ((∀ s s', act step w s = act step w s') ∨ (Set.range (act step w)).ncard + k ≤ Nat.card S) := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp, .inr (by simpa using Set.ncard_le_card (Set.range (act step ([] : List E))))⟩
    | succ k ih =>
      obtain ⟨w, hl, hw⟩ := ih
      by_cases hc : ∀ s s', act step w s = act step w s'
      · exact ⟨w, hl.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)), .inl hc⟩
      have hw := hw.resolve_left hc
      push Not at hc
      obtain ⟨s, s', hne⟩ := hc
      obtain ⟨v, hv, he⟩ := two (act step w s) (act step w s')
      refine ⟨w ++ v, by rw [List.length_append, Nat.succ_mul]; exact add_le_add hl hv, .inr ?_⟩
      have hr : Set.range (act step (w ++ v)) = act step v '' Set.range (act step w) := by
        rw [← Set.range_comp]; exact congrArg _ (funext fun _ => act_append ..)
      have hlt : (act step v '' Set.range (act step w)).ncard < (Set.range (act step w)).ncard := by
        refine lt_of_le_of_ne (Set.ncard_image_le (Set.toFinite _)) fun hcard => hne ?_
        exact Set.injOn_of_ncard_image_eq hcard (Set.toFinite _) ⟨s, rfl⟩ ⟨s', rfl⟩ he
      rw [hr]; omega
  obtain ⟨w, hl, hw⟩ := key (Nat.card S - 1)
  refine ⟨w, hl, hw.elim id fun hw s s' => ?_⟩
  have : 0 < Nat.card S := Nat.card_pos_iff.2 ⟨⟨s⟩, ‹_›⟩
  exact (Set.ncard_le_one (Set.toFinite (Set.range (act step w)))).1 (by omega) _ ⟨s, rfl⟩ _ ⟨s', rfl⟩

/-- **Collapse up to what `f` will ever show**, with the same bound. -/
theorem exists_reset_class {O : Type*} [Finite S] (f : S → O)
    (h : ∀ s s', ∃ w : List E, ∀ u, f (act step (w ++ u) s) = f (act step (w ++ u) s')) :
    ∃ w : List E, w.length ≤ (Nat.card S - 1) * (Nat.card S).choose 2 ∧
      ∀ s s' u, f (act step (w ++ u) s) = f (act step (w ++ u) s') := by
  let r : Setoid S := ⟨fun s s' => ∀ u, f (act step u s) = f (act step u s'),
    fun _ _ => rfl, fun h u => (h u).symm, fun h h' u => (h u).trans (h' u)⟩
  let st : E → Quotient r → Quotient r := fun e => Quotient.map (step e) fun _ _ h u => h (e :: u)
  have hst (w : List E) (s : S) : act st w ⟦s⟧ = ⟦act step w s⟧ := by
    induction w generalizing s with
    | nil => rfl
    | cons e w ih => exact ih _
  have hiff (w : List E) (s s' : S) : act st w ⟦s⟧ = act st w ⟦s'⟧ ↔
      ∀ u, f (act step (w ++ u) s) = f (act step (w ++ u) s') := by
    rw [hst, hst, Quotient.eq]; simp only [act_append]; rfl
  obtain ⟨w, hl, hw⟩ := exists_reset (step := st) (Quotient.ind₂ fun s s' =>
    (h s s').imp fun w hw => (hiff w s s').2 hw)
  have hle : Nat.card (Quotient r) ≤ Nat.card S := Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  exact ⟨w, hl.trans (Nat.mul_le_mul (by omega) (Nat.choose_le_choose 2 hle)), fun s s' => (hiff w s s').1 (hw _ _)⟩
end Lists

/-! ## Greedy covers -/

/-- The allowance for `n` items when `b` sets cover them. -/
noncomputable def allowance (b n : ℕ) : ℝ := if n < b then n else b * (1 + Real.log (n / b))

/-- Removing a share of at least `1 / b` uses at least one unit of allowance. -/
theorem greedy_step {b m c : ℕ} (hc : 0 < c) (h : m + c ≤ b * c) : allowance b m + 1 ≤ allowance b (m + c) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold allowance
  by_cases h1 : m + c < b
  · rw [ite_eq_left (by omega), ite_eq_left h1]; push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  rw [ite_eq_right h1]
  have hlog : 0 ≤ Real.log ((m + c : ℕ) / b) :=
    Real.log_nonneg ((one_le_div hb').2 (by exact_mod_cast not_lt.1 h1))
  by_cases h2 : m < b
  · rw [ite_eq_left h2]
    have : (m : ℝ) + 1 ≤ b := by exact_mod_cast h2
    nlinarith
  · rw [ite_eq_right h2]
    have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hn : (0 : ℝ) < (m + c : ℕ) := by push_cast; positivity
    have h3 : 1 - (m : ℝ) / (m + c : ℕ) ≤ Real.log ((m + c : ℕ) / m) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hn hm)
      rwa [inv_div] at this
    have h4 : Real.log ((m + c : ℕ) / b) - Real.log (m / b) = Real.log ((m + c : ℕ) / m) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    have h5 : 1 ≤ b * (1 - (m : ℝ) / (m + c : ℕ)) := by
      rw [one_sub_div hn.ne', ← mul_div_assoc, le_div_iff₀ hn]; push_cast
      have : ((m + c : ℕ) : ℝ) ≤ b * c := by exact_mod_cast h
      push_cast at this; linarith
    nlinarith

theorem allowance_nonneg (b n : ℕ) : 0 ≤ allowance b n := by
  unfold allowance
  split_ifs with h
  · positivity
  · obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    · have : 0 ≤ Real.log ((n : ℝ) / b) :=
        Real.log_nonneg ((one_le_div (by exact_mod_cast hb)).2 (by exact_mod_cast not_lt.1 h))
      positivity

theorem allowance_le (b n : ℕ) : allowance b n ≤ (1 + Real.log n) * b := by
  unfold allowance
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · split_ifs <;> simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.log_nonneg hn'
  split_ifs with h
  · have : (n : ℝ) ≤ b := by exact_mod_cast h.le
    nlinarith
  · obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [Real.log_div (by positivity) (by positivity)]
    have := Real.log_nonneg hb'
    nlinarith

end B4
#print axioms B4.exists_reset_class
#print axioms B4.exists_list_forall
#print axioms B4.greedy_step
#print axioms B4.minimal_nonconst_iff
