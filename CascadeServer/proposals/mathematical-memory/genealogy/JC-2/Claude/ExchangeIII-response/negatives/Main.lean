import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace XN
open Set

section Raw
variable {W T R A : Type}

/-- Worlds of `S` that could have sent report `r` to test `t`. -/
def post (rep : T → W → R → Prop) (t : T) (r : R) (S : Set W) : Set W := {w | w ∈ S ∧ rep t w r}

/-- One answer serves every world left. -/
def Done (ok : W → A → Prop) (S : Set W) : Prop := ∃ a, ∀ w ∈ S, ok w a

/-- An adaptive plan of worst depth at most `n`. A test is legal when every world left has
some report; only replies that can occur must be continued. Reports may overlap. -/
def Fit (rep : T → W → R → Prop) (ok : W → A → Prop) : ℕ → Set W → Prop
  | 0, S => Done ok S
  | n+1, S => Done ok S ∨ ∃ t, (∀ w ∈ S, ∃ r, rep t w r) ∧
      ∀ r, (post rep t r S).Nonempty → Fit rep ok n (post rep t r S)

variable {rep : T → W → R → Prop} {ok : W → A → Prop}

theorem Fit.of_done {S : Set W} (h : Done ok S) : ∀ n, Fit rep ok n S
  | 0 => h
  | _+1 => Or.inl h

theorem Fit.succ : ∀ {n : ℕ} {S : Set W}, Fit rep ok n S → Fit rep ok (n+1) S
  | 0, _, h => Or.inl h
  | _+1, _, Or.inl h => Or.inl h
  | _+1, _, Or.inr ⟨t, c, h⟩ => Or.inr ⟨t, c, fun r hr => (h r hr).succ⟩

theorem Fit.mono {n m : ℕ} {S : Set W} (h : Fit rep ok n S) (k : n ≤ m) : Fit rep ok m S := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Fit.answerable : ∀ {n : ℕ} {S : Set W}, Fit rep ok n S → ∀ w ∈ S, ∃ a, ok w a
  | 0, _, ⟨a, h⟩, w, hw => ⟨a, h w hw⟩
  | _+1, _, Or.inl ⟨a, h⟩, w, hw => ⟨a, h w hw⟩
  | _+1, _, Or.inr ⟨_, c, h⟩, w, hw => by
      obtain ⟨r, hr⟩ := c w hw
      exact (h r ⟨w, hw, hr⟩).answerable w ⟨hw, hr⟩

instance decPost [∀ t w r, Decidable (rep t w r)] (t : T) (r : R) (S : Set W)
    [DecidablePred (· ∈ S)] : DecidablePred (· ∈ post rep t r S) :=
  fun w => inferInstanceAs (Decidable (w ∈ S ∧ rep t w r))

instance decDone [Fintype W] [Fintype A] [∀ w a, Decidable (ok w a)] (S : Set W)
    [DecidablePred (· ∈ S)] : Decidable (Done ok S) :=
  inferInstanceAs (Decidable (∃ a, ∀ w, w ∈ S → ok w a))

instance decFit [Fintype W] [Fintype T] [Fintype R] [Fintype A]
    [∀ t w r, Decidable (rep t w r)] [∀ w a, Decidable (ok w a)] :
    ∀ (n : ℕ) (S : Set W) [DecidablePred (· ∈ S)], Decidable (Fit rep ok n S)
  | 0, S, _ => decDone S
  | n+1, S, _ =>
    haveI : ∀ t r, Decidable (Fit rep ok n (post rep t r S)) := fun _ _ => decFit n _
    haveI : ∀ t r, Decidable (post rep t r S).Nonempty := fun t r =>
      inferInstanceAs (Decidable (∃ w, w ∈ post rep t r S))
    inferInstanceAs (Decidable (Done ok S ∨ ∃ t, (∀ w, w ∈ S → ∃ r, rep t w r) ∧
      ∀ r, (post rep t r S).Nonempty → Fit rep ok n (post rep t r S)))
end Raw

/-- A case: worlds, tests, reports, answers and a nonempty set of starting worlds. -/
structure Case where
  (W T R A : Type)
  rep : T → W → R → Prop
  ok : W → A → Prop
  S : Set W
  ne : S.Nonempty

def Fits (n : ℕ) (c : Case) : Prop := Fit c.rep c.ok n c.S

def prodRep (a b : Case) : a.T ⊕ b.T → a.W × b.W → a.R ⊕ b.R → Prop
  | .inl t, w, .inl r => a.rep t w.1 r
  | .inr t, w, .inr r => b.rep t w.2 r
  | _, _, _ => False

/-- Both cases together: every pair of worlds possible, each test touches one side, and an
answer is a pair of answers. Policies may interleave as they like. -/
def Case.both (a b : Case) : Case where
  W := a.W × b.W
  T := a.T ⊕ b.T
  R := a.R ⊕ b.R
  A := a.A × b.A
  rep := prodRep a b
  ok w x := a.ok w.1 x.1 ∧ b.ok w.2 x.2
  S := a.S ×ˢ b.S
  ne := a.ne.prod b.ne

theorem done_both (a b : Case) {S : Set a.W} {S' : Set b.W} (h : S.Nonempty) (h' : S'.Nonempty) :
    Done (a.both b).ok (S ×ˢ S') ↔ Done a.ok S ∧ Done b.ok S' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.1, fun w hw => (hx (w, v) ⟨hw, hv⟩).1⟩, ⟨x.2, fun w hw => (hx (u, w) ⟨hu, hw⟩).2⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), fun w hw => ⟨hx _ hw.1, hy _ hw.2⟩⟩

theorem post_l (a b : Case) (S : Set a.W) (S' : Set b.W) (t r) :
    post (a.both b).rep (.inl t) (.inl r) (S ×ˢ S') = post a.rep t r S ×ˢ S' := by
  ext w; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
theorem post_r (a b : Case) (S : Set a.W) (S' : Set b.W) (t r) :
    post (a.both b).rep (.inr t) (.inr r) (S ×ˢ S') = S ×ˢ post b.rep t r S' := by
  ext w; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem split (a b : Case) : ∀ (n : ℕ) (S : Set a.W) (S' : Set b.W), S.Nonempty → S'.Nonempty →
    Fit (a.both b).rep (a.both b).ok n (S ×ˢ S') →
    ∃ i j, Fit a.rep a.ok i S ∧ Fit b.rep b.ok j S' ∧ i + j ≤ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro S S' h h' H
    obtain ⟨p, q⟩ := (done_both a b h h').1 H
    exact ⟨0, 0, p, q, le_rfl⟩
  | succ n ih =>
    intro S S' h h' H
    rcases H with H | ⟨t, c, H⟩
    · obtain ⟨p, q⟩ := (done_both a b h h').1 H
      exact ⟨0, 0, p, q, by omega⟩
    · obtain ⟨u, hu⟩ := h
      obtain ⟨v, hv⟩ := h'
      cases t with
      | inl t =>
        have key : ∀ r, (post a.rep t r S).Nonempty →
            ∃ i j, Fit a.rep a.ok i (post a.rep t r S) ∧ Fit b.rep b.ok j S' ∧ i + j ≤ n := by
          intro r hr
          apply ih _ _ hr ⟨v, hv⟩
          have := H (.inl r)
          rw [post_l] at this
          exact this (hr.prod ⟨v, hv⟩)
        have cov : ∀ w ∈ S, ∃ r, a.rep t w r := by
          intro w hw
          obtain ⟨r, hr⟩ := c (w, v) ⟨hw, hv⟩
          cases r with
          | inl r => exact ⟨r, hr⟩
          | inr r => exact hr.elim
        obtain ⟨r, hr⟩ := cov u hu
        obtain ⟨i₀, j₀, _, hj₀, hn₀⟩ := key r ⟨u, hu, hr⟩
        have ex : ∃ j, Fit b.rep b.ok j S' := ⟨j₀, hj₀⟩
        have hle := Nat.find_min' ex hj₀
        refine ⟨n - Nat.find ex + 1, Nat.find ex, Or.inr ⟨t, cov, fun r hr => ?_⟩,
          Nat.find_spec ex, by omega⟩
        obtain ⟨i, j, hi, hj, hij⟩ := key r hr
        have := Nat.find_min' ex hj
        exact hi.mono (by omega)
      | inr t =>
        have key : ∀ r, (post b.rep t r S').Nonempty →
            ∃ i j, Fit a.rep a.ok i S ∧ Fit b.rep b.ok j (post b.rep t r S') ∧ i + j ≤ n := by
          intro r hr
          apply ih _ _ ⟨u, hu⟩ hr
          have := H (.inr r)
          rw [post_r] at this
          exact this (Set.Nonempty.prod ⟨u, hu⟩ hr)
        have cov : ∀ w ∈ S', ∃ r, b.rep t w r := by
          intro w hw
          obtain ⟨r, hr⟩ := c (u, w) ⟨hu, hw⟩
          cases r with
          | inr r => exact ⟨r, hr⟩
          | inl r => exact hr.elim
        obtain ⟨r, hr⟩ := cov v hv
        obtain ⟨i₀, j₀, hi₀, _, hn₀⟩ := key r ⟨v, hv, hr⟩
        have ex : ∃ i, Fit a.rep a.ok i S := ⟨i₀, hi₀⟩
        have hle := Nat.find_min' ex hi₀
        refine ⟨Nat.find ex, n - Nat.find ex + 1, Nat.find_spec ex,
          Or.inr ⟨t, cov, fun r hr => ?_⟩, by omega⟩
        obtain ⟨i, j, hi, hj, hij⟩ := key r hr
        have := Nat.find_min' ex hi
        exact hj.mono (by omega)

theorem join_r (a b : Case) {S : Set a.W} (h : S.Nonempty) (hd : Done a.ok S) :
    ∀ (j : ℕ) (S' : Set b.W), S'.Nonempty → Fit b.rep b.ok j S' →
      Fit (a.both b).rep (a.both b).ok j (S ×ˢ S') := by
  intro j
  induction j with
  | zero => intro S' h' H; exact (done_both a b h h').2 ⟨hd, H⟩
  | succ j ih =>
    intro S' h' H
    rcases H with H | ⟨t, c, H⟩
    · exact Or.inl ((done_both a b h h').2 ⟨hd, H⟩)
    · refine Or.inr ⟨.inr t, fun w hw => ?_, fun r hr => ?_⟩
      · obtain ⟨r, hr⟩ := c w.2 hw.2; exact ⟨.inr r, hr⟩
      · cases r with
        | inl r => obtain ⟨w, _, hw⟩ := hr; exact hw.elim
        | inr r =>
          rw [post_r] at hr ⊢
          exact ih _ hr.snd (H r hr.snd)

theorem join (a b : Case) {j : ℕ} {S' : Set b.W} (h' : S'.Nonempty) (H' : Fit b.rep b.ok j S') :
    ∀ (i : ℕ) (S : Set a.W), S.Nonempty → Fit a.rep a.ok i S →
      Fit (a.both b).rep (a.both b).ok (i + j) (S ×ˢ S') := by
  intro i
  induction i with
  | zero => intro S h H; simpa using join_r a b h H j S' h' H'
  | succ i ih =>
    intro S h H
    rcases H with H | ⟨t, c, H⟩
    · exact (join_r a b h H j S' h' H').mono (by omega)
    · rw [show i + 1 + j = (i + j) + 1 by omega]
      refine Or.inr ⟨.inl t, fun w hw => ?_, fun r hr => ?_⟩
      · obtain ⟨r, hr⟩ := c w.1 hw.1; exact ⟨.inl r, hr⟩
      · cases r with
        | inr r => obtain ⟨w, _, hw⟩ := hr; exact hw.elim
        | inl r =>
          rw [post_l] at hr ⊢
          exact ih _ hr.fst (H r hr.fst)

open Classical in
/-- Exact worst-case cost, `⊤` when no finite plan exists. -/
noncomputable def cost (c : Case) : ℕ∞ :=
  if h : ∃ n, Fits n c then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem cost_le (c : Case) (n : ℕ) : cost c ≤ n ↔ Fits n c := by
  classical
  unfold cost
  split
  next h =>
    rw [Nat.cast_le]
    exact ⟨fun k => (Nat.find_spec h).mono k, fun k => Nat.find_min' h k⟩
  next h => exact ⟨fun k => by simp at k, fun k => (h ⟨n, k⟩).elim⟩

theorem ext_le {x y : ℕ∞} (h : ∀ n : ℕ, x ≤ n ↔ y ≤ n) : x = y := by
  apply le_antisymm
  · cases y with
    | top => exact le_top
    | coe y => exact (h y).2 le_rfl
  · cases x with
    | top => exact le_top
    | coe x => exact (h x).1 le_rfl

theorem fits_both (a b : Case) (n : ℕ) : Fits n (a.both b) ↔ cost a + cost b ≤ n := by
  constructor
  · intro h
    obtain ⟨i, j, hi, hj, hn⟩ := split a b n a.S b.S a.ne b.ne h
    calc cost a + cost b ≤ (i : ℕ∞) + j := add_le_add ((cost_le a i).2 hi) ((cost_le b j).2 hj)
      _ ≤ n := by exact_mod_cast hn
  · intro h
    have ha : cost a ≠ ⊤ := fun e => by simp [e] at h
    have hb : cost b ≠ ⊤ := fun e => by simp [e] at h
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.1 ha
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hb
    rw [← hi, ← hj] at h
    exact (join a b b.ne ((cost_le b j).1 hj.ge) i a.S a.ne ((cost_le a i).1 hi.ge)).mono
      (by exact_mod_cast h)

/-- Costs of independent cases add, impossible cases included. No finiteness is assumed. -/
theorem cost_both (a b : Case) : cost (a.both b) = cost a + cost b :=
  ext_le fun n => (cost_le _ n).trans (fits_both a b n)

/-! ### Every cost occurs -/

/-- `k+1` worlds, each needing its own label; test `t` asks whether the world is `t`. -/
def ask (t w : ℕ) (r : Bool) : Prop := (r = true ↔ w = t)
def own (w a : ℕ) : Prop := w = a
def chain (k : ℕ) : Case where
  W := ℕ
  T := ℕ
  R := Bool
  A := ℕ
  rep := ask
  ok := own
  S := {w | w ≤ k}
  ne := ⟨0, Nat.zero_le _⟩

theorem chain_lower : ∀ (n : ℕ) (S : Set ℕ), Fit ask own n S →
    ∃ F : Finset ℕ, S ⊆ F ∧ F.card ≤ n + 1 := by
  have dn : ∀ (n : ℕ) (S : Set ℕ), Done own S → ∃ F : Finset ℕ, S ⊆ F ∧ F.card ≤ n + 1 := by
    rintro n S ⟨a, h⟩
    refine ⟨{a}, fun w hw => ?_, by simp⟩
    have : w = a := h w hw
    simp [this]
  intro n
  induction n with
  | zero => exact fun S h => dn 0 S h
  | succ n ih =>
    rintro S (h | ⟨t, _, h⟩)
    · exact dn _ S h
    · by_cases e : (post ask t false S).Nonempty
      · obtain ⟨F, hF, hc⟩ := ih _ (h false e)
        refine ⟨insert t F, fun w hw => ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
        by_cases q : w = t
        · simp [q]
        · have : w ∈ F := hF ⟨hw, by simp [ask, q]⟩
          simp [this]
      · refine ⟨{t}, fun w hw => ?_, by simp⟩
        by_contra q
        exact e ⟨w, hw, by simpa [ask] using q⟩

theorem chain_upper : ∀ k, Fit ask own k {w : ℕ | w ≤ k} := by
  intro k
  induction k with
  | zero => exact ⟨0, fun w hw => Nat.le_zero.1 hw⟩
  | succ k ih =>
    refine Or.inr ⟨k+1, fun w _ => ⟨decide (w = k+1), by simp [ask]⟩, fun r _ => ?_⟩
    cases r with
    | true => exact Fit.of_done (show Done own (post ask (k+1) true {w : ℕ | w ≤ k+1}) from
        ⟨k+1, fun w hw => hw.2.1 rfl⟩) _
    | false =>
      have : post ask (k+1) false {w : ℕ | w ≤ k+1} = {w : ℕ | w ≤ k} := by
        ext w
        constructor
        · rintro ⟨h, q⟩
          have h : w ≤ k+1 := h
          have : w ≠ k+1 := fun e => by simpa using q.2 e
          show w ≤ k
          omega
        · intro h
          have h : w ≤ k := h
          exact ⟨show w ≤ k+1 by omega, by simp [ask]; omega⟩
      exact this ▸ ih

theorem cost_chain (k : ℕ) : cost (chain k) = k := by
  apply ext_le
  intro n
  rw [cost_le, Nat.cast_le]
  constructor
  · intro h
    obtain ⟨F, hF, hc⟩ := chain_lower n _ h
    have : Finset.range (k+1) ⊆ F := fun w hw =>
      hF (show w ≤ k by have := Finset.mem_range.1 hw; omega)
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega
  · exact fun h => Fit.mono (chain_upper k) h

/-! ### What a summary must keep -/

/-- Exact cost, capped at budget plus one. -/
noncomputable def cap (n : ℕ) (c : Case) : ℕ∞ := min (cost c) (n + 1)

theorem cap_eq_iff (n : ℕ) (a a' : Case) :
    cap n a = cap n a' ↔ ∀ k ≤ n, (cost a ≤ (k : ℕ) ↔ cost a' ≤ (k : ℕ)) := by
  have aux : ∀ (c : Case) (k : ℕ), k ≤ n → (cost c ≤ (k : ℕ) ↔ cap n c ≤ (k : ℕ)) := by
    intro c k hk
    have : ¬ ((n : ℕ∞) + 1 ≤ k) := by exact_mod_cast (by omega : ¬ n + 1 ≤ k)
    simp [cap, min_le_iff, this]
  constructor
  · intro h k hk; rw [aux a k hk, aux a' k hk, h]
  · intro h
    apply ext_le
    intro k
    by_cases hk : k ≤ n
    · rw [← aux a k hk, ← aux a' k hk, h k hk]
    · have : (n : ℕ∞) + 1 ≤ k := by exact_mod_cast (by omega : n + 1 ≤ k)
      exact ⟨fun _ => (min_le_right _ _).trans this, fun _ => (min_le_right _ _).trans this⟩

/-- `a` and `a'` cannot be told apart at budget `n` by any partner in `P`. -/
def Same (P : Set Case) (n : ℕ) (a a' : Case) : Prop :=
  ∀ b ∈ P, (Fits n (a.both b) ↔ Fits n (a'.both b))

/-- Exactly the thresholds `k = n - cost b`, for partners `b` within budget, are visible. -/
theorem same_iff (P : Set Case) (n : ℕ) (a a' : Case) :
    Same P n a a' ↔ ∀ k j : ℕ, k + j = n → (∃ b ∈ P, cost b = (j : ℕ)) →
      (cost a ≤ (k : ℕ) ↔ cost a' ≤ (k : ℕ)) := by
  have aux : ∀ (c b : Case) (k j : ℕ), k + j = n → cost b = (j : ℕ) →
      (Fits n (c.both b) ↔ cost c ≤ (k : ℕ)) := by
    intro c b k j h hb
    rw [fits_both, hb, ← h, Nat.cast_add]
    exact ENat.add_le_add_iff_right (ENat.natCast_ne_top j)
  constructor
  · rintro h k j e ⟨b, hb, hc⟩
    rw [← aux a b k j e hc, ← aux a' b k j e hc]; exact h b hb
  · intro h b hb
    by_cases q : cost b ≤ (n : ℕ)
    · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (fun e : cost b = ⊤ => by simp [e] at q)
      have hjn : j ≤ n := by rw [← hj] at q; exact_mod_cast q
      rw [aux a b (n - j) j (by omega) hj.symm, aux a' b (n - j) j (by omega) hj.symm]
      exact h _ j (by omega) ⟨b, hb, hj.symm⟩
    · have no : ∀ c : Case, ¬ Fits n (c.both b) := fun c hc =>
        q (le_trans le_add_self ((fits_both c b n).1 hc))
      exact ⟨fun x => (no _ x).elim, fun x => (no _ x).elim⟩

/-- Against every partner, indistinguishable at budget `n` means equal capped cost. -/
theorem same_univ (n : ℕ) (a a' : Case) : Same univ n a a' ↔ cap n a = cap n a' := by
  rw [same_iff, cap_eq_iff]
  exact ⟨fun h k hk => h k (n - k) (by omega) ⟨chain (n-k), trivial, cost_chain _⟩,
    fun h k j e _ => h k (by omega)⟩

/-- A summary decides every joint budget-`n` question exactly when it determines capped cost. -/
theorem summary_iff {K : Type*} (σ : Case → K) (n : ℕ) :
    (∃ g : K → K → Prop, ∀ a b, Fits n (a.both b) ↔ g (σ a) (σ b)) ↔
      ∀ a a', σ a = σ a' → cap n a = cap n a' := by
  constructor
  · rintro ⟨g, hg⟩ a a' e
    exact (same_univ n a a').1 fun b _ => by rw [hg, hg, e]
  · intro h
    refine ⟨fun x y => ∃ a b, σ a = x ∧ σ b = y ∧ Fits n (a.both b), fun a b =>
      ⟨fun k => ⟨a, b, rfl, rfl, k⟩, ?_⟩⟩
    rintro ⟨a', b', ea, eb, k⟩
    have h1 := ((same_univ n a' a).2 (h _ _ ea) b' trivial).1 k
    have comm : ∀ c d : Case, Fits n (c.both d) ↔ Fits n (d.both c) := fun c d => by
      rw [fits_both, fits_both, add_comm]
    exact (comm _ _).1 (((same_univ n b' b).2 (h _ _ eb) a trivial).1 ((comm _ _).1 h1))

/-- Capped costs compose by capped addition, so any number of cases can be folded in. -/
theorem cap_both (n : ℕ) (a b : Case) : cap n (a.both b) = min (cap n a + cap n b) (n + 1) := by
  unfold cap
  rw [cost_both]
  rcases le_total (cost a) ((n : ℕ∞) + 1) with h | h
  · rcases le_total (cost b) ((n : ℕ∞) + 1) with h' | h'
    · rw [min_eq_left h, min_eq_left h']
    · rw [min_eq_right h', min_eq_right (h'.trans le_add_self), min_eq_right le_add_self]
  · rw [min_eq_right h, min_eq_right (h.trans le_self_add), min_eq_right le_self_add]

/-- Capped cost is coarsest for a class of partners exactly when that class realises every
cost from zero to the budget. -/
theorem cap_coarsest_iff (P : Set Case) (n : ℕ) :
    (∀ a a', Same P n a a' → cap n a = cap n a') ↔ ∀ j ≤ n, ∃ b ∈ P, cost b = (j : ℕ) := by
  constructor
  · intro h j hj
    by_contra no
    have := h (chain (n - j)) (chain (n - j + 1)) ((same_iff P n _ _).2 fun k i e hi => by
      have : i ≠ j := fun q => no (q ▸ hi)
      rw [cost_chain, cost_chain, Nat.cast_le, Nat.cast_le]
      omega)
    have := ((cap_eq_iff n _ _).1 this (n - j) (by omega)).1 (by rw [cost_chain])
    rw [cost_chain, Nat.cast_le] at this
    omega
  · intro h a a' s
    exact (cap_eq_iff n a a').2 fun k hk =>
      (same_iff P n a a').1 s k (n - k) (by omega) (h _ (by omega))

/-- Against one-test partners alone, one bit suffices: does the case fit `n` tests? -/
theorem one_test_partner (n : ℕ) (a a' : Case) :
    Same {b | cost b = (1 : ℕ)} (n+1) a a' ↔ (Fits n a ↔ Fits n a') := by
  rw [same_iff, ← cost_le, ← cost_le]
  constructor
  · intro h; exact h n 1 rfl ⟨chain 1, cost_chain 1, cost_chain 1⟩
  · rintro h k j e ⟨b, hb, hc⟩
    have : (1 : ℕ) = j := by have := hb.symm.trans hc; exact_mod_cast this
    have : k = n := by omega
    exact this ▸ h

/-- If the budget may vary, exact cost is already forced with no partner at all. -/
theorem alone (a a' : Case) : (∀ n, Fits n a ↔ Fits n a') ↔ cost a = cost a' :=
  ⟨fun h => ext_le fun n => by rw [cost_le, cost_le, h n],
   fun h n => by rw [← cost_le, ← cost_le, h]⟩

/-! ### The terminal rule -/

theorem cost_zero (c : Case) : cost c = 0 ↔ Done c.ok c.S := by
  rw [← nonpos_iff_eq_zero]; exact_mod_cast cost_le c 0

/-- Fix any answer rule and start. If no answer serves the start but each world has one, some
menu costs one test and another can never finish. The rule fixes only whether cost is zero. -/
theorem terminal_only_zero {W A : Type} (ok : W → A → Prop) (S : Set W) (ne : S.Nonempty)
    (nd : ¬ Done ok S) (an : ∀ w ∈ S, ∃ a, ok w a) :
    cost ⟨W, Unit, W, A, fun _ w r => r = w, ok, S, ne⟩ = 1 ∧
    cost ⟨W, Empty, Unit, A, fun _ _ _ => True, ok, S, ne⟩ = ⊤ := by
  constructor
  · apply le_antisymm
    · rw [← Nat.cast_one, cost_le]
      refine Or.inr ⟨(), fun w _ => ⟨w, rfl⟩, fun r hr => ?_⟩
      obtain ⟨w, hw, e⟩ := hr
      obtain ⟨a, ha⟩ := an w hw
      refine ⟨a, fun v hv => ?_⟩
      have : v = w := hv.2.symm.trans e
      exact this ▸ ha
    · rw [Order.one_le_iff_ne_zero]
      exact fun h => nd ((cost_zero _).1 h)
  · unfold cost
    rw [dite_eq_right]
    rintro ⟨n, h⟩
    cases n with
    | zero => exact nd h
    | succ n => rcases h with h | ⟨t, _⟩
                · exact nd h
                · exact t.elim

/-- With only two starting worlds the finite costs are 0 and 1, so a finite gap between two
unsolved menus needs at least three. Any tests and reports are allowed. -/
theorem two_worlds (c : Case) (x y : c.W) (h : c.S ⊆ {x, y}) (n : ℕ) (H : Fits n c) :
    Fits 1 c := by
  suffices ∀ n S, S ⊆ ({x, y} : Set c.W) → Fit c.rep c.ok n S → Fit c.rep c.ok 1 S from
    this n _ h H
  intro n
  induction n with
  | zero => intro S _ H; exact H.succ
  | succ n ih =>
    rintro S hS (H | ⟨t, cv, H⟩)
    · exact Or.inl H
    · by_cases q : ∃ r, (post c.rep t r S).Nonempty ∧ post c.rep t r S = S
      · obtain ⟨r, hr, e⟩ := q
        have := H r hr
        rw [e] at this
        exact ih S hS this
      · refine Or.inr ⟨t, cv, fun r hr => ?_⟩
        have hf := H r hr
        obtain ⟨w, hw⟩ := hr
        obtain ⟨a, ha⟩ := hf.answerable w hw
        refine ⟨a, fun v hv => ?_⟩
        by_cases e : v = w
        · exact e ▸ ha
        · exfalso
          refine q ⟨r, ⟨w, hw⟩, Set.Subset.antisymm (fun _ z => z.1) fun z hz => ?_⟩
          have hz' := hS hz
          have hv' := hS hv.1
          have hw' := hS hw.1
          simp only [mem_insert_iff, mem_singleton_iff] at hz' hv' hw'
          have : z = v ∨ z = w := by
            rcases hz' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
              rcases hw' with rfl | rfl <;> simp_all
          rcases this with rfl | rfl
          · exact hv
          · exact hw

/-! ### Their example, exactly -/

/-- `true` is "left"/"yes". State 0 may say only left, 1 only right, 2 and 3 either. -/
def overlap (w : Fin 4) (r : Bool) : Prop := (w = 0 → r = true) ∧ (w = 1 → r = false)
instance (w r) : Decidable (overlap w r) := by unfold overlap; infer_instance

/-- Tests 1,2,3 ask whether the state is that number; test 0 is the overlapping one. -/
def singles (t : Fin 4) (w : Fin 4) (r : Bool) : Prop :=
  if t = 0 then overlap w r else r = decide (w = t)
instance (t w r) : Decidable (singles t w r) := by unfold singles; infer_instance

/-- Test 0 is the same overlapping one; tests 1 and 2 read a binary digit. -/
def digits (t : Fin 3) (w : Fin 4) (r : Bool) : Prop :=
  if t = 0 then overlap w r else if t = 1 then r = decide (w.val % 2 = 1) else r = decide (2 ≤ w.val)
instance (t w r) : Decidable (digits t w r) := by unfold digits; infer_instance

def label {m : ℕ} (w a : Fin m) : Prop := w = a
instance {m} (w a : Fin m) : Decidable (label w a) := by unfold label; infer_instance

def singlesFrom (S : Set (Fin 4)) (ne : S.Nonempty) : Case := ⟨_, _, _, _, singles, label, S, ne⟩
def digitsAll : Case := ⟨_, _, _, _, digits, label, {w | w.val < 4}, ⟨0, by decide⟩⟩
def singlesAll : Case := singlesFrom {w | w.val < 4} ⟨0, by decide⟩
def bit : Case := ⟨Fin 2, Unit, Bool, Fin 2, fun _ w r => r = decide (w = 1), label,
  {w | w.val < 2}, ⟨0, by decide⟩⟩

theorem cost_eq (c : Case) (n : ℕ) (h : Fits (n+1) c) (h' : ¬ Fits n c) :
    cost c = ((n+1 : ℕ) : ℕ∞) := by
  apply ext_le
  intro k
  rw [cost_le, Nat.cast_le]
  refine ⟨fun hk => ?_, fun hk => h.mono hk⟩
  by_contra q
  exact h' (hk.mono (by omega))

instance (n : ℕ) : DecidablePred (· ∈ {w : Fin n | w.val < n}) := fun w =>
  inferInstanceAs (Decidable (w.val < n))
instance (k : ℕ) : DecidablePred (· ∈ {w : Fin 4 | w.val < k}) := fun w =>
  inferInstanceAs (Decidable (w.val < k))
instance (k : ℕ) : DecidablePred (· ∈ {w : Fin 3 | w.val < k}) := fun w =>
  inferInstanceAs (Decidable (w.val < k))
instance (k : ℕ) : DecidablePred (· ∈ {w : Fin 2 | w.val < k}) := fun w =>
  inferInstanceAs (Decidable (w.val < k))

theorem cost_singlesAll : cost singlesAll = (3 : ℕ) := cost_eq _ 2
  (show Fit singles label 3 {w : Fin 4 | w.val < 4} by decide +kernel)
  (show ¬ Fit singles label 2 {w : Fin 4 | w.val < 4} by decide +kernel)
theorem cost_digitsAll : cost digitsAll = (2 : ℕ) := cost_eq _ 1
  (show Fit digits label 2 {w : Fin 4 | w.val < 4} by decide +kernel)
  (show ¬ Fit digits label 1 {w : Fin 4 | w.val < 4} by decide +kernel)
theorem cost_bit : cost bit = (1 : ℕ) := cost_eq _ 0
  (show Fit (fun (_ : Unit) (w : Fin 2) (r : Bool) => r = decide (w = 1)) label 1
    {w : Fin 2 | w.val < 2} by decide +kernel)
  (show ¬ Fit (fun (_ : Unit) (w : Fin 2) (r : Bool) => r = decide (w = 1)) label 0
    {w : Fin 2 | w.val < 2} by decide +kernel)

/-- Same worlds, answers and rule; four tests against three once the binary case is added. -/
theorem their_example : cost (singlesAll.both bit) = (4 : ℕ) ∧ cost (digitsAll.both bit) = (3 : ℕ) := by
  rw [cost_both, cost_both, cost_singlesAll, cost_digitsAll, cost_bit]
  exact ⟨by norm_num, by norm_num⟩

/-- Their first example: starts {0,1} and {0,1,2} have no valid answer, but cost 1 and 2. -/
theorem their_starts :
    cost (singlesFrom {w | w.val < 2} ⟨0, by decide⟩) = (1 : ℕ) ∧
    cost (singlesFrom {w | w.val < 3} ⟨0, by decide⟩) = (2 : ℕ) :=
  ⟨cost_eq _ 0 (show Fit singles label 1 {w : Fin 4 | w.val < 2} by decide +kernel)
    (show ¬ Fit singles label 0 {w : Fin 4 | w.val < 2} by decide +kernel),
   cost_eq _ 1 (show Fit singles label 2 {w : Fin 4 | w.val < 3} by decide +kernel)
    (show ¬ Fit singles label 1 {w : Fin 4 | w.val < 3} by decide +kernel)⟩

/-- Three worlds already give a finite gap with one yes/no test in one menu and two in the
other. Answer 0 serves worlds 0 and 1, answer 1 serves world 2. -/
def rule3 (w : Fin 3) (a : Fin 2) : Prop := (a = 1 ↔ w = 2)
instance (w a) : Decidable (rule3 w a) := by unfold rule3; infer_instance
def good3 (_ : Fin 1) (w : Fin 3) (r : Bool) : Prop := r = decide (w = 2)
instance (t w r) : Decidable (good3 t w r) := by unfold good3; infer_instance
def poor3 (t : Fin 2) (w : Fin 3) (r : Bool) : Prop := r = decide (w.val = t.val)
instance (t w r) : Decidable (poor3 t w r) := by unfold poor3; infer_instance

theorem three_worlds :
    cost ⟨_, _, _, _, good3, rule3, {w | w.val < 3}, ⟨0, by decide⟩⟩ = (1 : ℕ) ∧
    cost ⟨_, _, _, _, poor3, rule3, {w | w.val < 3}, ⟨0, by decide⟩⟩ = (2 : ℕ) :=
  ⟨cost_eq _ 0 (show Fit good3 rule3 1 {w : Fin 3 | w.val < 3} by decide +kernel)
    (show ¬ Fit good3 rule3 0 {w : Fin 3 | w.val < 3} by decide +kernel),
   cost_eq _ 1 (show Fit poor3 rule3 2 {w : Fin 3 | w.val < 3} by decide +kernel)
    (show ¬ Fit poor3 rule3 1 {w : Fin 3 | w.val < 3} by decide +kernel)⟩

end XN

#print axioms XN.cost_both
#print axioms XN.cost_chain
#print axioms XN.summary_iff
#print axioms XN.same_iff
#print axioms XN.same_univ
#print axioms XN.cap_both
#print axioms XN.cap_coarsest_iff
#print axioms XN.one_test_partner
#print axioms XN.alone
#print axioms XN.cost_zero
#print axioms XN.terminal_only_zero
#print axioms XN.two_worlds
#print axioms XN.their_example
#print axioms XN.their_starts
#print axioms XN.three_worlds
