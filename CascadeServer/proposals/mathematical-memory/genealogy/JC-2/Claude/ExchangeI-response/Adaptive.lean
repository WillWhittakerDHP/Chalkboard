import Mathlib
/-! Tests whose reports may be false at most `k` times. How much can choosing the next test from earlier reports save?
Worlds: `m` groups of two. A world accepts every answer except those that name it; an answer names one world in each group.
Test `none` names a group, falsely in all others. Test `some i` names a world of group `i`, falsely only at the other world of that group. -/
set_option autoImplicit false
namespace Budget
variable {m : ℕ}

abbrev World (m : ℕ) := Fin m × Bool
/-- how many false reports there have been, in each world -/
abbrev Tally (m : ℕ) := World m → ℕ
/-- some answer is acceptable in every world with at most `k` false reports -/
def Done (k : ℕ) (e : Tally m) : Prop := ∃ f : Fin m → Bool, ∀ w, e w ≤ k → f w.1 ≠ w.2
def Report : Option (Fin m) → Type
  | none => Fin m
  | some _ => Bool
def lie : (t : Option (Fin m)) → Report t → World m → ℕ
  | none, r, w => if w.1 = (show Fin m from r) then 0 else 1
  | some i, c, w => if w.1 = i ∧ w.2 ≠ (show Bool from c) then 1 else 0
/-- a strategy that uses earlier reports is finished within `n` tests, whatever is reported -/
def Adaptive (k : ℕ) : ℕ → Tally m → Prop
  | 0, e => Done k e
  | n + 1, e => Done k e ∨ ∃ t, ∀ r, Adaptive k n (e + lie t r)
/-- the tests `ts`, fixed in advance, finish whatever is reported -/
def Fixed (k : ℕ) : List (Option (Fin m)) → Tally m → Prop
  | [], e => Done k e
  | t :: ts, e => ∀ r, Fixed k ts (e + lie t r)

theorem done_iff (k : ℕ) (e : Tally m) : Done k e ↔ ∀ i, ∃ b, k < e (i, b) := by
  constructor
  · rintro ⟨f, h⟩ i
    exact ⟨f i, not_le.1 fun hle => h (i, f i) hle rfl⟩
  · intro h; choose f hf using h
    exact ⟨f, fun ⟨i, b⟩ hw hb => by have := hf i; simp only at hb; rw [hb] at this; omega⟩

theorem not_fixed (k : ℕ) (i : Fin m) : ∀ (ts : List (Option (Fin m))) (e : Tally m), e (i, false) ≤ k → e (i, true) ≤ k →
    ts.count (some i) + e (i, false) + e (i, true) ≤ 2 * k → ¬ Fixed k ts e
  | [], e, h0, h1, _, h => by
    obtain ⟨b, hb⟩ := (done_iff k e).1 h i; cases b <;> omega
  | none :: ts, e, h0, h1, hc, h => by
    refine not_fixed k i ts _ ?_ ?_ ?_ (h (show Fin m from i)) <;> simp [lie] at hc ⊢ <;> omega
  | some j :: ts, e, h0, h1, hc, h => by
    by_cases hj : i = j
    · subst hj
      simp only [List.count_cons_self] at hc
      by_cases hlt : e (i, false) < k
      · refine not_fixed k i ts _ ?_ ?_ ?_ (h true) <;> simp [lie] <;> omega
      · refine not_fixed k i ts _ ?_ ?_ ?_ (h false) <;> simp [lie] <;> omega
    · have hc' : (some j :: ts).count (some i) = ts.count (some i) := by
        rw [List.count_cons_of_ne]; simpa using fun h => hj h.symm
      rw [hc'] at hc
      refine not_fixed k i ts _ ?_ ?_ ?_ (h true) <;> simp [lie, hj] <;> omega

theorem sum_count_le : ∀ ts : List (Option (Fin m)), ∑ i, ts.count (some i) ≤ ts.length
  | [] => by simp
  | none :: ts => by simpa using (sum_count_le ts).trans (Nat.le_succ _)
  | some j :: ts => by
    have := sum_count_le ts
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have : ∑ i : Fin m, (if (some j == some i) = true then 1 else 0) = 1 := by simp
    omega

/-- Fixed in advance, at least `m (2k+1)` tests are needed. -/
theorem fixed_needs (k : ℕ) (ts : List (Option (Fin m))) (h : Fixed k ts 0) : m * (2 * k + 1) ≤ ts.length := by
  by_contra hlt
  obtain ⟨i, hi⟩ : ∃ i, ts.count (some i) < 2 * k + 1 := by
    by_contra hn; push Not at hn
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hn i
    simp at this
    exact hlt (this.trans (sum_count_le ts))
  exact not_fixed k i ts 0 (by simp) (by simp) (by simp; omega) h

theorem finish (k : ℕ) (i : Fin m) : ∀ (n : ℕ) (e : Tally m), (∀ j, j ≠ i → ∃ b, k < e (j, b)) →
    2 * k + 1 ≤ n + e (i, false) + e (i, true) → Adaptive k n e := by
  intro n
  induction n with
  | zero =>
    intro e ho hn
    refine (done_iff k e).2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      by_cases h : k < e (j, false)
      · exact ⟨_, h⟩
      · exact ⟨true, by omega⟩
    · exact ho j hj
  | succ n ih =>
    intro e ho hn
    refine Or.inr ⟨some i, fun c => ih _ (fun j hj => ?_) ?_⟩
    · obtain ⟨b, hb⟩ := ho j hj; exact ⟨b, by simp [lie, hj, hb]⟩
    · cases (show Bool from c) <;> simp [lie] <;> omega

/-- the tally when only group reports have been made, `x j` of them false in group `j` -/
def grp (x : Fin m → ℕ) : Tally m := fun w => x w.1

theorem narrow (k : ℕ) : ∀ (n s : ℕ) (x : Fin m → ℕ), s + n = 3 * k + 2 → (∀ i j, i ≠ j → s ≤ x i + x j) →
    (∃ i j, i ≠ j ∧ x i ≤ k ∧ x j ≤ k) → Adaptive k n (grp x) := by
  intro n
  induction n with
  | zero => rintro s x hs hx ⟨i, j, hij, hi, hj⟩; have := hx i j hij; omega
  | succ n ih =>
    rintro s x hs hx ⟨i, j, hij, hi, hj⟩
    refine Or.inr ⟨none, fun r => ?_⟩
    let y : Fin m → ℕ := fun l => x l + if l = (show Fin m from r) then 0 else 1
    have hy : grp x + lie none r = grp y := by ext w; simp [grp, lie, y]
    rw [hy]
    have hsum : ∀ a b, a ≠ b → s + 1 ≤ y a + y b := by
      intro a b hab; have := hx a b hab; simp only [y]
      by_cases ha : a = (show Fin m from r)
      · have hb : b ≠ (show Fin m from r) := fun hb => hab (ha.trans hb.symm)
        rw [ite_eq_left ha, ite_eq_right hb]; omega
      · rw [ite_eq_right ha]; omega
    by_cases h2 : ∃ a b, a ≠ b ∧ y a ≤ k ∧ y b ≤ k
    · exact ih (s + 1) y (by omega) hsum h2
    push Not at h2
    have hyi : y i ≤ k + 1 := by simp only [y]; split <;> omega
    have hyj : y j ≤ k + 1 := by simp only [y]; split <;> omega
    -- at most one group is still whole; some other group has exactly crossed the budget
    obtain ⟨a, b, hab, hb, hrest⟩ : ∃ a b, a ≠ b ∧ y b ≤ k + 1 ∧ ∀ c, c ≠ a → k < y c := by
      by_cases ha : ∃ a, y a ≤ k
      · obtain ⟨a, ha⟩ := ha
        by_cases hai : a = i
        · exact ⟨a, j, by rw [hai]; exact hij, hyj, fun c hc => h2 a c (Ne.symm hc) ha⟩
        · exact ⟨a, i, hai, hyi, fun c hc => h2 a c (Ne.symm hc) ha⟩
      · push Not at ha; exact ⟨i, j, hij, hyj, fun c _ => ha c⟩
    refine finish k a n _ (fun c hc => ⟨true, hrest c hc⟩) ?_
    have := hsum a b hab
    have := hrest b (Ne.symm hab)
    simp only [grp]; omega

/-- Choosing from earlier reports, `3k+2` tests suffice for any number of groups. -/
theorem adaptive_suffices (k : ℕ) (hm : 2 ≤ m) : Adaptive k (3 * k + 2) (0 : Tally m) := by
  have : (0 : Tally m) = grp 0 := rfl
  rw [this]
  exact narrow k _ 0 0 (by omega) (by simp) ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp, by simp⟩

/-- At every error budget the saving from adapting exceeds any factor. -/
theorem unbounded_advantage (k c : ℕ) : ∃ m, Adaptive k (3 * k + 2) (0 : Tally m) ∧
    ∀ ts, Fixed k ts (0 : Tally m) → c * (3 * k + 2) ≤ ts.length := by
  refine ⟨2 * c + 2, adaptive_suffices k (by omega), fun ts h => (?_ : _ ≤ _).trans (fixed_needs k ts h)⟩
  nlinarith
/-- one false report more in some world of group `i` for each test of that group -/
theorem fixed_of_counts (k : ℕ) : ∀ (ts : List (Option (Fin m))) (e : Tally m),
    (∀ i, 2 * k + 1 ≤ ts.count (some i) + e (i, false) + e (i, true)) → Fixed k ts e
  | [], e, h => (done_iff k e).2 fun i => by
    have := h i; simp only [List.count_nil] at this
    by_cases h' : k < e (i, false)
    · exact ⟨_, h'⟩
    · exact ⟨true, by omega⟩
  | t :: ts, e, h => fun r => fixed_of_counts k ts _ fun i => by
    have hi := h i
    cases t with
    | none => simp at hi; simp only [Pi.add_apply]; omega
    | some j =>
      by_cases hj : i = j
      · subst hj; simp only [List.count_cons_self] at hi
        cases (show Bool from r) <;> simp [lie] <;> omega
      · have hc : (some j :: ts).count (some i) = ts.count (some i) := by
          rw [List.count_cons_of_ne]; simpa using fun h => hj h.symm
        rw [hc] at hi; simp only [Pi.add_apply]; omega
/-- and that many suffice: `2k+1` tests of each group -/
theorem fixed_exact (k : ℕ) : ∃ ts : List (Option (Fin m)), ts.length = m * (2 * k + 1) ∧ Fixed k ts 0 := by
  refine ⟨(List.finRange m).flatMap fun i => List.replicate (2 * k + 1) (some i), by simp [List.length_flatMap], fixed_of_counts k _ _ fun i => ?_⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  rw [hl]; simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
end Budget
#print axioms Budget.fixed_needs
#print axioms Budget.fixed_exact
#print axioms Budget.adaptive_suffices
#print axioms Budget.unbounded_advantage
