import Mathlib
namespace N2
open MulAction

/-! ## 1. Fibre law -/
theorem factors_iff {P Q R : Type*} [Nonempty R] (q : P → Q) (α : P → R) :
    (∃ β : Q → R, ∀ p, β (q p) = α p) ↔ ∀ p p', q p = q p' → α p = α p' := by
  constructor
  · rintro ⟨β, h⟩ p p' e; rw [← h, ← h, e]
  · intro h
    classical
    refine ⟨fun y => if k : ∃ p, q p = y then α k.choose else Classical.arbitrary R, fun p => ?_⟩
    have k : ∃ p', q p' = q p := ⟨p, rfl⟩
    simp only [k, dite_eq_left]
    exact h _ _ k.choose_spec

/-! ## 2. The turning bearer -/
section Pivot
variable {I : Type*} [DecidableEq I]

def Up (F : Finset I → Prop) : Prop := ∀ ⦃A B⦄, A ⊆ B → F A → F B
/-- `i` is where `F` first holds as the bearers in `l` are taken in turn. -/
def Pivot (F : Finset I → Prop) (l : List I) (i : I) : Prop :=
  ∃ p s, l = p ++ i :: s ∧ ¬ F p.toFinset ∧ F (insert i p.toFinset)
def Arr (A : Finset I) (l : List I) : Prop := l.Nodup ∧ l.toFinset = A
def MinS (F : Finset I → Prop) (M : Finset I) : Prop := F M ∧ ∀ B ⊆ M, F B → B = M

theorem pivot_exists {F : Finset I → Prop} (h0 : ¬ F ∅) {l : List I} (h : F l.toFinset) :
    ∃ i, Pivot F l i := by
  have key : ∀ (s p : List I), ¬ F p.toFinset → F (p ++ s).toFinset →
      ∃ i, Pivot F (p ++ s) i := by
    intro s
    induction s with
    | nil => intro p hp h; simp at h; exact absurd h hp
    | cons a s ih =>
      intro p hp h
      by_cases ha : F (insert a p.toFinset)
      · exact ⟨a, p, s, rfl, hp, ha⟩
      · have e : p ++ a :: s = (p ++ [a]) ++ s := by simp
        rw [e] at h ⊢
        refine ih _ ?_ h
        have : (p ++ [a]).toFinset = insert a p.toFinset := by ext; simp
        rwa [this]
  simpa using key l [] (by simpa using h0) (by simpa using h)

theorem pivot_unique {F : Finset I → Prop} (hF : Up F) {l : List I} {i j : I}
    (hi : Pivot F l i) (hj : Pivot F l j) : i = j := by
  obtain ⟨p, s, rfl, hp, hp'⟩ := hi
  obtain ⟨q, t, e, hq, hq'⟩ := hj
  rcases List.append_eq_append_iff.1 e with ⟨a, rfl, h⟩ | ⟨a, rfl, h⟩
  · cases a with
    | nil => simp at h; exact h.1
    | cons b a =>
      simp at h; obtain ⟨rfl, -⟩ := h
      exact absurd (hF (by intro x; simp; tauto) hp') hq
  · cases a with
    | nil => simp at h; exact h.1.symm
    | cons b a =>
      simp at h; obtain ⟨rfl, -⟩ := h
      exact absurd (hF (by intro x; simp; tauto) hq') hp

theorem exists_minS {F : Finset I → Prop} {B : Finset I} (h : F B) : ∃ M ⊆ B, MinS F M := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases k : ∃ C ⊂ B, F C
    · obtain ⟨C, hC, hF⟩ := k
      obtain ⟨M, hM, hm⟩ := ih C hC hF
      exact ⟨M, hM.trans hC.1, hm⟩
    · refine ⟨B, subset_rfl, h, fun C hC hF => ?_⟩
      by_contra ne
      exact k ⟨C, hC.ssubset_of_ne ne, hF⟩

/-- Forgetting the order turns the turning bearer into membership of a minimal support. -/
theorem pivot_iff_support {F : Finset I → Prop} (hF : Up F) (A : Finset I) (i : I) :
    (∃ l, Arr A l ∧ Pivot F l i) ↔ ∃ M ⊆ A, MinS F M ∧ i ∈ M := by
  constructor
  · rintro ⟨_, ⟨-, hA⟩, p, s, rfl, hp, hp'⟩
    obtain ⟨M, hM, hm⟩ := exists_minS hp'
    refine ⟨M, fun x hx => ?_, hm, ?_⟩
    · have := hM hx; rw [← hA]; simp at this ⊢; tauto
    · by_contra hi
      exact hp (hF ((Finset.subset_insert_iff_of_notMem hi).1 hM) hm.1)
  · rintro ⟨M, hMA, hm, hi⟩
    refine ⟨(M.erase i).toList ++ i :: (A \ M).toList, ⟨?_, ?_⟩, _, _, rfl, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, ?_, ?_⟩
      · simp [Finset.nodup_toList, hi]
      · intro a ha b hb e
        subst e
        simp at ha hb
        rcases hb with h | h
        · exact ha.1 h
        · exact h.2 ha.2
    · ext x
      simp only [List.toFinset_append, List.toFinset_cons, Finset.toList_toFinset,
        Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (h | rfl | h)
        exacts [hMA h.2, hMA hi, h.1]
      · intro h; by_cases x = i <;> by_cases x ∈ M <;> tauto
    · simp only [Finset.toList_toFinset]
      intro h
      have := hm.2 _ (Finset.erase_subset _ _) h
      rw [← this] at hi; simp at hi
    · simpa [Finset.insert_erase hi] using hm.1

/-- Exactly when no order is needed. -/
theorem order_free_iff {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) {A : Finset I} (hA : F A) :
    (∃ i, ∀ l, Arr A l → Pivot F l i) ↔ ∃ i ∈ A, ∀ B ⊆ A, (F B ↔ i ∈ B) := by
  constructor
  · rintro ⟨i, h⟩
    have only : ∀ M ⊆ A, MinS F M → M = {i} := by
      intro M hM hm
      have sub : ∀ j ∈ M, j = i := fun j hj => by
        obtain ⟨l, hl, hp⟩ := (pivot_iff_support hF A j).2 ⟨M, hM, hm, hj⟩
        exact pivot_unique hF hp (h l hl)
      have ne : M.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact h0 hm.1
      exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨ne, sub⟩
    obtain ⟨M, hM, hm⟩ := exists_minS hA
    have e := only M hM hm; subst e
    refine ⟨i, by simpa using hM, fun B hB => ⟨fun hFB => ?_, fun hi => hF (by simpa) hm.1⟩⟩
    obtain ⟨N, hN, hn⟩ := exists_minS hFB
    have e := only N (hN.trans hB) hn; subst e; simpa using hN
  · rintro ⟨i, hi, h⟩
    refine ⟨i, fun l hl => ?_⟩
    obtain ⟨j, hj⟩ := pivot_exists h0 (l := l) (by rw [hl.2]; exact hA)
    obtain ⟨M, hM, hm, hjM⟩ := (pivot_iff_support hF A j).1 ⟨l, hl, hj⟩
    have hiM := (h M hM).1 hm.1
    have : ({i} : Finset I) = M := hm.2 _ (by simpa) ((h _ (by simpa)).2 (by simp))
    rw [← this] at hjM; simp at hjM; exact hjM ▸ hj

/-- No bearer under any order iff the condition fails. -/
theorem no_pivot_iff {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) (A : Finset I) :
    (∀ l, Arr A l → ∀ i, ¬ Pivot F l i) ↔ ¬ F A := by
  constructor
  · intro h hA
    have hl : Arr A A.toList := ⟨A.nodup_toList, by simp⟩
    obtain ⟨i, hi⟩ := pivot_exists h0 (l := A.toList) (by simpa using hA)
    exact h _ hl i hi
  · rintro h l ⟨-, rfl⟩ i ⟨p, s, rfl, -, k⟩
    exact h (hF (by intro x; simp; tauto) k)

/-- When support never needs company. -/
theorem singly_borne_iff {F : Finset I → Prop} (hF : Up F) :
    (∀ M, MinS F M → ∃ i, M = {i}) ↔ ∀ B, F B ↔ ∃ i ∈ B, F {i} := by
  constructor
  · refine fun h B => ⟨fun hB => ?_, fun ⟨i, hi, k⟩ => hF (by simpa) k⟩
    obtain ⟨M, hM, hm⟩ := exists_minS hB
    obtain ⟨i, rfl⟩ := h M hm
    exact ⟨i, by simpa using hM, hm.1⟩
  · intro h M hm
    obtain ⟨i, hi, k⟩ := (h M).1 hm.1
    exact ⟨i, (hm.2 _ (by simpa) k).symm⟩

/-! ## 3. Properties and sources: the one-place case -/
def Met {V : Type*} (x : I → V) (v : V) (B : Finset I) : Prop := ∃ i ∈ B, x i = v

theorem met_up {V : Type*} (x : I → V) (v : V) : Up (Met x v) :=
  fun _ _ h ⟨i, hi, e⟩ => ⟨i, h hi, e⟩

theorem met_support {V : Type*} (x : I → V) (v : V) (A : Finset I) (i : I) :
    (∃ l, Arr A l ∧ Pivot (Met x v) l i) ↔ i ∈ A ∧ x i = v := by
  rw [pivot_iff_support (met_up x v)]
  constructor
  · rintro ⟨M, hM, ⟨⟨j, hj, e⟩, hm⟩, hi⟩
    have := hm {j} (by simpa) ⟨j, by simp, e⟩
    rw [← this] at hi; simp at hi; subst hi; exact ⟨hM hj, e⟩
  · rintro ⟨hi, e⟩
    refine ⟨{i}, by simpa, ⟨⟨i, by simp, e⟩, fun B hB ⟨j, hj, _⟩ => ?_⟩, by simp⟩
    have := hB hj; simp at this; subst this
    exact Finset.Subset.antisymm hB (by simpa)

/-- The arresting barrier is the turning bearer of "a closed one has been met". -/
theorem pivot_met_iff_find (x : I → Bool) (l : List I) (i : I) :
    Pivot (Met x true) l i ↔ l.find? x = some i := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨p, s, rfl, h, k⟩
    have h' : ∀ a ∈ p, x a = false := fun a ha => by
      by_contra c; exact h ⟨a, by simpa, by simpa using c⟩
    refine ⟨?_, p, s, rfl, fun a ha => by simp [h' a ha]⟩
    obtain ⟨j, hj, e⟩ := k
    simp at hj
    rcases hj with rfl | hj
    · exact e
    · simp [h' j hj] at e
  · rintro ⟨hx, p, s, rfl, h⟩
    refine ⟨p, s, rfl, ?_, i, by simp, hx⟩
    rintro ⟨j, hj, e⟩
    have := h j (by simpa using hj); simp [e] at this

/-- With the order dropped, the arrest is fixed exactly when one barrier is closed. -/
theorem arrest_order_free_iff (x : I → Bool) (A : Finset I) :
    (∃ i, ∀ l, Arr A l → l.find? x = some i) ↔ ∃! i, i ∈ A ∧ x i = true := by
  constructor
  · rintro ⟨i, h⟩
    have hp : ∀ l, Arr A l → Pivot (Met x true) l i := fun l hl =>
      (pivot_met_iff_find x l i).2 (h l hl)
    refine ⟨i, (met_support x true A i).1 ⟨A.toList, ⟨A.nodup_toList, by simp⟩,
      hp _ ⟨A.nodup_toList, by simp⟩⟩, fun j hj => ?_⟩
    obtain ⟨l, hl, k⟩ := (met_support x true A j).2 hj
    exact pivot_unique (met_up x true) k (hp l hl)
  · rintro ⟨i, ⟨hi, e⟩, u⟩
    refine ⟨i, fun l hl => ?_⟩
    obtain ⟨j, hj⟩ := pivot_exists (F := Met x true) (by simp [Met]) (l := l)
      (by rw [hl.2]; exact ⟨i, hi, e⟩)
    have := u j ((met_support x true A j).1 ⟨l, hl, hj⟩)
    subst this; exact (pivot_met_iff_find x l j).1 hj

/-- Values with bearers dropped fix the assignment only if all bearers agree. -/
theorem anonymous_iff {V : Type*} (x : I → V) :
    (∀ σ : Equiv.Perm I, x ∘ σ = x) ↔ ∀ i j, x i = x j := by
  constructor
  · intro h i j; simpa using (congrFun (h (Equiv.swap i j)) j)
  · intro h σ; funext i; exact h _ _

/-! ## 4. Barriers -/
theorem verdict_order_blind {A : Finset I} {l l' : List I} (h : Arr A l) (h' : Arr A l')
    (x : I → Bool) : l.any x = l'.any x := by
  have m : ∀ a, a ∈ l ↔ a ∈ l' := fun a => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, h.2, h'.2]
  rw [Bool.eq_iff_iff]; simp [m]

theorem arrests_give_order : ∀ {l l' : List I}, l.Nodup → l'.Nodup →
    (∀ x : I → Bool, l.find? x = l'.find? x) → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, h => by simpa using h fun _ => true
  | a :: l, [], _, _, h => by simpa using h fun _ => true
  | a :: l, b :: l', n, n', h => by
    have e : a = b := by simpa using h fun _ => true
    subst e
    rw [List.nodup_cons] at n n'
    congr 1
    refine arrests_give_order n.2 n'.2 fun x => ?_
    have k := h fun i => x i && decide (i ≠ a)
    have c : ∀ m : List I, a ∉ m → m.find? (fun i => x i && decide (i ≠ a)) = m.find? x := by
      intro m hm
      induction m with
      | nil => rfl
      | cons d m ih =>
        simp at hm
        have : d ≠ a := fun e => hm.1 e.symm
        simp only [List.find?_cons, ih hm.2, this, ne_eq, not_false_eq_true, decide_true,
          Bool.and_true]
    have k' : l.find? (fun i => x i && decide (i ≠ a)) =
        l'.find? (fun i => x i && decide (i ≠ a)) := by simpa [List.find?_cons] using k
    rwa [c l n.1, c l' n'.1] at k'

/-- A report invariant under equality of all verdicts leaves every alternative in place. -/
theorem verdicts_exclude_nothing (F : Finset I → Prop) {A : Finset I} (Λ : List I → Prop)
    (hΛ : ∀ l l', (∀ x : I → Bool, l.any x = l'.any x) → Λ l → Λ l')
    {l₀ : List I} (h₀ : Arr A l₀) (hl : Λ l₀) (i : I) :
    (∃ l, Arr A l ∧ Λ l ∧ Pivot F l i) ↔ ∃ l, Arr A l ∧ Pivot F l i :=
  ⟨fun ⟨l, a, _, p⟩ => ⟨l, a, p⟩,
   fun ⟨l, a, p⟩ => ⟨l, a, hΛ l₀ l (verdict_order_blind h₀ a) hl, p⟩⟩
end Pivot

example : (∀ x : Bool → Bool, [false, true].any x = [true, false].any x) ∧
    [false, true].find? (fun _ => true) ≠ [true, false].find? (fun _ => true) := by decide
/-- The arrest does not fix the setting either. -/
example : [false, true].find? (fun _ => true) = [false, true].find? (fun i => !i) := by decide

/-! ## 5. Symmetry does not explain every failure: `0 ∨ (1 ∧ 2)` -/
def G (B : Finset (Fin 3)) : Prop := 0 ∈ B ∨ (1 ∈ B ∧ 2 ∈ B)
instance : DecidablePred G := fun _ => by unfold G; infer_instance

theorem G_up : Up G := fun _ _ h k => k.imp (@h _) (And.imp (@h _) (@h _))
theorem zero_named : ∀ σ : Equiv.Perm (Fin 3), (∀ B, G (B.image σ) ↔ G B) → σ 0 = 0 := by decide
theorem zero_not_forced : ¬ ∃ i, ∀ l, Arr Finset.univ l → Pivot G l i := by
  rw [order_free_iff G_up (by decide) (by decide)]; decide

/-- Placing the idle bearer 2 excludes neither 0 nor 1; placing 0 against 1 settles. -/
def Two (B : Finset (Fin 3)) : Prop := 0 ∈ B ∨ 1 ∈ B
theorem idle_report : Pivot Two [2, 0, 1] 0 ∧ Pivot Two [2, 1, 0] 1 :=
  ⟨⟨[2], [1], rfl, by simp [Two], by simp [Two]⟩, ⟨[2], [0], rfl, by simp [Two], by simp [Two]⟩⟩

/-! ## 6. What any added structure must have -/
section Sym
variable {I E : Type*} [MulAction (Equiv.Perm I) E]

/-- A nameless rule choosing a member of each nonempty set of bearers, using `E`. -/
def Selector (f : E → Set I → I) : Prop :=
  (∀ e S, S.Nonempty → f e S ∈ S) ∧
  ∀ (σ : Equiv.Perm I) e S, S.Nonempty → f (σ • e) (σ '' S) = σ (f e S)

theorem selector_rigid {f : E → Set I → I} (hf : Selector f) (e : E) (σ : Equiv.Perm I)
    (h : σ • e = e) : σ = 1 := by
  ext i
  let S : Set I := {j | ∃ n : ℤ, (σ ^ n) i = j}
  have ne : S.Nonempty := ⟨i, 0, rfl⟩
  have hS : σ '' S = S := by
    ext j; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨1 + n, by rw [zpow_add]; simp⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(σ ^ (n - 1)) i, ⟨n - 1, rfl⟩, by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring⟩
  have fx := hf.2 σ e S ne
  rw [h, hS] at fx
  obtain ⟨n, hn⟩ := hf.1 e S ne
  rw [← hn] at fx
  have : (σ ^ n) i = (σ ^ n) (σ i) := by
    rw [fx.trans rfl, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
    congr 1; exact (Commute.refl σ).zpow_right n
  simpa using ((σ ^ n).injective this).symm

theorem rigid_selector [Nonempty I]
    (h : ∀ (e : E) (σ : Equiv.Perm I), σ • e = e → σ = 1) :
    ∃ f : E → Set I → I, Selector f := by
  classical
  let r : E → E := fun e => (Quotient.mk (orbitRel (Equiv.Perm I) E) e).out
  have hr : ∀ e, ∃ g : Equiv.Perm I, g • r e = e := fun e =>
    (orbitRel_apply.1 (Quotient.exact (Quotient.out_eq
      (Quotient.mk (orbitRel (Equiv.Perm I) E) e)).symm))
  choose g hg using hr
  have rr : ∀ (σ : Equiv.Perm I) e, r (σ • e) = r e := fun σ e => by
    have : Quotient.mk (orbitRel (Equiv.Perm I) E) (σ • e) = Quotient.mk _ e :=
      Quotient.sound (orbitRel_apply.2 ⟨σ, rfl⟩)
    simp only [r, this]
  have gg : ∀ (σ : Equiv.Perm I) e, g (σ • e) = σ * g e := fun σ e => by
    have h1 : g (σ • e) • r e = σ • e := by rw [← rr σ e]; exact hg _
    have h2 : ((σ * g e)⁻¹ * g (σ • e)) • r e = r e := by
      rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, hg]
    exact (inv_mul_eq_one.1 (h _ _ h2)).symm
  let c : Set I → I := fun S => if k : S.Nonempty then k.choose else Classical.arbitrary I
  have hc : ∀ S : Set I, S.Nonempty → c S ∈ S := fun S k => by
    simp only [c, k, dite_eq_left]; exact k.choose_spec
  refine ⟨fun e S => g e (c (g e ⁻¹' S)), fun e S ⟨i, hi⟩ => ?_, fun σ e S _ => ?_⟩
  · exact hc (g e ⁻¹' S) ⟨(g e).symm i, by simpa using hi⟩
  · have : (g (σ • e)) ⁻¹' (σ '' S) = g e ⁻¹' S := by
      ext j; simp [gg]
    simp only [this]; simp [gg]

/-- With `n` bearers, at least `n!` arrangements. -/
theorem selector_card [Fintype I] [DecidableEq I] [Fintype E] [Nonempty E]
    {f : E → Set I → I} (hf : Selector f) : (Fintype.card I).factorial ≤ Fintype.card E := by
  rw [← Fintype.card_perm]
  obtain ⟨e⟩ := ‹Nonempty E›
  refine Fintype.card_le_of_injective (fun σ : Equiv.Perm I => σ • e) fun σ τ h => ?_
  have : (τ⁻¹ * σ) • e = e := by
    rw [mul_smul, inv_smul_eq_iff]; exact h
  exact (inv_mul_eq_one.1 (selector_rigid hf e _ this)).symm
end Sym

/-- Attributions expressible from `e`: one for each bearer fixed by what fixes `e`. -/
theorem expressible_iff {Γ E I : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ I] (e : E) (i : I) :
    (∃ f : orbit Γ e → I, (∀ (g : Γ) y, f (g • y) = g • f y) ∧ f ⟨e, mem_orbit_self e⟩ = i) ↔
      stabilizer Γ e ≤ stabilizer Γ i := by
  constructor
  · rintro ⟨f, hf, rfl⟩ g hg
    rw [mem_stabilizer_iff] at hg ⊢
    rw [← hf]; congr 1; exact Subtype.ext hg
  · intro h
    choose k hk using fun y : orbit Γ e => y.2
    have hk' : ∀ y, k y • e = y := hk
    have key : ∀ a b : Γ, a • e = b • e → a • i = b • i := fun a b hab => by
      have : b⁻¹ * a ∈ stabilizer Γ e := by
        rw [mem_stabilizer_iff, mul_smul, hab, inv_smul_smul]
      have := h this
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this; exact this
    refine ⟨fun y => k y • i, fun g y => ?_, ?_⟩
    · rw [← mul_smul]; exact key _ _ (by rw [hk', mul_smul, hk']; rfl)
    · conv_rhs => rw [← one_smul Γ i]
      exact key _ _ (by rw [hk', one_smul])

#print axioms factors_iff
#print axioms pivot_exists
#print axioms pivot_unique
#print axioms pivot_iff_support
#print axioms order_free_iff
#print axioms no_pivot_iff
#print axioms singly_borne_iff
#print axioms met_support
#print axioms pivot_met_iff_find
#print axioms arrest_order_free_iff
#print axioms anonymous_iff
#print axioms verdict_order_blind
#print axioms arrests_give_order
#print axioms verdicts_exclude_nothing
#print axioms zero_named
#print axioms zero_not_forced
#print axioms idle_report
#print axioms selector_rigid
#print axioms rigid_selector
#print axioms selector_card
#print axioms expressible_iff
end N2
