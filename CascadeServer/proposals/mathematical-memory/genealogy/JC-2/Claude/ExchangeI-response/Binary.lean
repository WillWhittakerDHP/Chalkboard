import Mathlib
/-! Codex's answer (JC-2, comment 8131750984): with two-valued tests the saving from adapting is still unbounded.
Groups are strings of `d` bits, two worlds in each. Test `bit j` reports the `j`th bit of the group; test `loc g` names a world of group `g`
and is false only at the other world of `g`. At most `k` reports are false. -/
set_option autoImplicit false
namespace Binary
variable {d : ℕ}
abbrev Grp (d : ℕ) := Fin d → Bool
abbrev World (d : ℕ) := Grp d × Bool
abbrev Tally (d : ℕ) := World d → ℕ
inductive Test (d : ℕ) | bit (j : Fin d) | loc (g : Grp d)
deriving DecidableEq
def lie : Test d → Bool → World d → ℕ
  | .bit j, c, w => if w.1 j = c then 0 else 1
  | .loc g, c, w => if w.1 = g ∧ w.2 ≠ c then 1 else 0
def Done (k : ℕ) (e : Tally d) : Prop := ∃ f : Grp d → Bool, ∀ w, e w ≤ k → f w.1 ≠ w.2
def Adaptive (k : ℕ) : ℕ → Tally d → Prop
  | 0, e => Done k e
  | n + 1, e => Done k e ∨ ∃ t, ∀ r, Adaptive k n (e + lie t r)
def Fixed (k : ℕ) : List (Test d) → Tally d → Prop
  | [], e => Done k e
  | t :: ts, e => ∀ r, Fixed k ts (e + lie t r)

theorem done_iff (k : ℕ) (e : Tally d) : Done k e ↔ ∀ g, ∃ b, k < e (g, b) := by
  constructor
  · rintro ⟨f, h⟩ g
    exact ⟨f g, not_le.1 fun hle => h (g, f g) hle rfl⟩
  · intro h; choose f hf using h
    exact ⟨f, fun ⟨g, b⟩ hw hb => by have := hf g; simp only at hb; rw [hb] at this; omega⟩

theorem not_fixed (k : ℕ) (g : Grp d) : ∀ (ts : List (Test d)) (e : Tally d), e (g, false) ≤ k → e (g, true) ≤ k →
    ts.count (.loc g) + e (g, false) + e (g, true) ≤ 2 * k → ¬ Fixed k ts e
  | [], e, h0, h1, _, h => by obtain ⟨b, hb⟩ := (done_iff k e).1 h g; cases b <;> omega
  | .bit j :: ts, e, h0, h1, hc, h => by
    rw [List.count_cons_of_ne (by simp)] at hc
    refine not_fixed k g ts _ ?_ ?_ ?_ (h (g j)) <;> simp [lie] <;> omega
  | .loc g' :: ts, e, h0, h1, hc, h => by
    by_cases hg : g = g'
    · subst hg
      simp only [List.count_cons_self] at hc
      by_cases hlt : e (g, false) < k
      · refine not_fixed k g ts _ ?_ ?_ ?_ (h true) <;> simp [lie] <;> omega
      · refine not_fixed k g ts _ ?_ ?_ ?_ (h false) <;> simp [lie] <;> omega
    · rw [List.count_cons_of_ne (by simpa using fun h => hg h.symm)] at hc
      refine not_fixed k g ts _ ?_ ?_ ?_ (h true) <;> simp [lie, hg] <;> omega

theorem sum_count_le : ∀ ts : List (Test d), ∑ g, ts.count (.loc g) ≤ ts.length
  | [] => by simp
  | .bit j :: ts => by
    have := sum_count_le ts
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]; simp; omega
  | .loc g :: ts => by
    have := sum_count_le ts
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have : ∑ i : Grp d, (if (Test.loc g == Test.loc i) = true then 1 else 0) = 1 := by simp
    omega

/-- Fixed in advance, `2^d (2k+1)` tests are needed. -/
theorem fixed_needs (k : ℕ) (ts : List (Test d)) (h : Fixed k ts 0) : 2 ^ d * (2 * k + 1) ≤ ts.length := by
  by_contra hlt
  obtain ⟨g, hg⟩ : ∃ g, ts.count (.loc g) < 2 * k + 1 := by
    by_contra hn; push Not at hn
    have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hn g
    simp at this
    exact hlt (this.trans (sum_count_le ts))
  exact not_fixed k g ts 0 (by simp) (by simp) (by simp; omega) h

theorem finish (k : ℕ) (g : Grp d) : ∀ (n : ℕ) (e : Tally d), (∀ g', g' ≠ g → ∀ b, k < e (g', b)) →
    2 * k + 1 ≤ n + e (g, false) + e (g, true) → Adaptive k n e := by
  intro n
  induction n with
  | zero =>
    intro e ho hn
    refine (done_iff k e).2 fun g' => ?_
    by_cases hg : g' = g
    · subst hg
      by_cases h : k < e (g', false)
      · exact ⟨_, h⟩
      · exact ⟨true, by omega⟩
    · exact ⟨true, ho g' hg true⟩
  | succ n ih =>
    intro e ho hn
    refine Or.inr ⟨.loc g, fun c => ih _ (fun g' hg b => by simpa [lie, hg] using ho g' hg b) ?_⟩
    cases c <;> simp [lie] <;> omega

/-- `2k+1` reports of one bit rule out every group with the minority value. -/
theorem majority (k n : ℕ) (j : Fin d) : ∀ (q a b : ℕ) (e : Tally d), a + b + q = 2 * k + 1 → (∀ w, w.1 j = false → a ≤ e w) →
    (∀ w, w.1 j = true → b ≤ e w) →
    (∀ e' : Tally d, e ≤ e' → (∃ c, ∀ w, w.1 j ≠ c → k < e' w) → Adaptive k n e') → Adaptive k (q + n) e := by
  intro q
  induction q with
  | zero =>
    intro a b e hs ha hb h
    rw [zero_add]
    by_cases hk : k < a
    · exact h e le_rfl ⟨true, fun w hw => hk.trans_le (ha w (by simpa using hw))⟩
    · exact h e le_rfl ⟨false, fun w hw => lt_of_lt_of_le (by omega) (hb w (by simpa using hw))⟩
  | succ q ih =>
    intro a b e hs ha hb h
    rw [Nat.add_right_comm]
    refine Or.inr ⟨.bit j, fun c => ?_⟩
    have mono : e ≤ e + lie (.bit j) c := fun w => Nat.le_add_right _ _
    cases c
    · refine ih a (b + 1) _ (by omega) (fun w hw => (ha w hw).trans (mono w)) (fun w hw => ?_) fun e' he => h e' (mono.trans he)
      simpa [lie, hw] using hb w hw
    · refine ih (a + 1) b _ (by omega) (fun w hw => ?_) (fun w hw => (hb w hw).trans (mono w)) fun e' he => h e' (mono.trans he)
      simpa [lie, hw] using ha w hw

theorem bits (k : ℕ) : ∀ (js : List (Fin d)) (e : Tally d), (∀ j, j ∉ js → ∃ c, ∀ w, w.1 j ≠ c → k < e w) →
    Adaptive k (js.length * (2 * k + 1) + (2 * k + 1)) e
  | [], e, h => by
    choose c hc using fun j => h j (by simp)
    refine finish k c _ e (fun g hg b => ?_) (by simp; omega)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hg
    exact hc j (g, b) hj
  | j :: js, e, h => by
    rw [List.length_cons, show (js.length + 1) * (2 * k + 1) + (2 * k + 1) = (2 * k + 1) + (js.length * (2 * k + 1) + (2 * k + 1)) by ring]
    refine majority k _ j _ 0 0 e (by omega) (by simp) (by simp) fun e' he hj => bits k js e' fun i hi => ?_
    by_cases hij : i = j
    · subst hij; exact hj
    · obtain ⟨c, hc⟩ := h i (by simp [hij, hi])
      exact ⟨c, fun w hw => (hc w hw).trans_le (he w)⟩

/-- Chosen from earlier reports, `(d+1)(2k+1)` two-valued tests suffice for `2^d` groups. -/
theorem adaptive_suffices (k : ℕ) : Adaptive k ((d + 1) * (2 * k + 1)) (0 : Tally d) := by
  have := bits k (List.finRange d) (0 : Tally d) (fun j hj => absurd (List.mem_finRange j) hj)
  rwa [List.length_finRange, ← Nat.succ_mul] at this

/-- Codex's claim: for every error budget the ratio is unbounded with two-valued tests. -/
theorem unbounded_binary (k c : ℕ) : ∃ d N, Adaptive k N (0 : Tally d) ∧ ∀ ts, Fixed k ts (0 : Tally d) → c * N ≤ ts.length := by
  obtain ⟨d, hd⟩ : ∃ d, c * (d + 1) ≤ 2 ^ d := by
    refine ⟨2 * c + 3, ?_⟩
    have h1 : c + 2 ≤ 2 ^ (c + 1) := by have := Nat.lt_two_pow_self (n := c + 1); omega
    calc c * (2 * c + 3 + 1) ≤ (c + 2) * (c + 2) * 2 := by nlinarith
      _ ≤ 2 ^ (c + 1) * 2 ^ (c + 1) * 2 := by gcongr
      _ = 2 ^ (2 * c + 3) := by ring
  refine ⟨d, _, adaptive_suffices k, fun ts h => le_trans ?_ (fixed_needs k ts h)⟩
  calc c * ((d + 1) * (2 * k + 1)) = c * (d + 1) * (2 * k + 1) := by ring
    _ ≤ _ := by gcongr
end Binary
#print axioms Binary.fixed_needs
#print axioms Binary.adaptive_suffices
#print axioms Binary.unbounded_binary
