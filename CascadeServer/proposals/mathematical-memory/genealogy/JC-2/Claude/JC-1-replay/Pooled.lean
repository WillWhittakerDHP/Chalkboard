import CascadeMemory.Organization.Views.Separation
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Dynamics.FutureEquivalence.BoundedTests
import Mathlib.Tactic

set_option autoImplicit false
open Finset
namespace SuffM7
open Classical

variable {M T A W : Type}

/-- The total weight of the members of `S` that give the answers `a` to the tests in `K`, jointly. -/
noncomputable def pooled [AddCommMonoid W] (obs : T → M → A) (S : Finset M) (w : M → W) (K : Finset T) (a : T → A) : W :=
  ∑ m ∈ S with ∀ t ∈ K, obs t m = a t, w m

/-- The totals for at most `k` tests at a time determine the weight of every member of `S`. -/
def Determines (W : Type) [AddCommMonoid W] (obs : T → M → A) (S : Finset M) (k : ℕ) : Prop :=
  ∀ w w' : M → W, (∀ K : Finset T, K.card ≤ k → ∀ a, pooled obs S w K a = pooled obs S w' K a) → ∀ m ∈ S, w m = w' m

/-- All tests together tell the members of `S` apart. -/
def Apart (obs : T → M → A) (S : Finset M) : Prop :=
  ∀ m ∈ S, ∀ m' ∈ S, (∀ t, obs t m = obs t m') → m = m'

/-- The joint answers to the tests in `K`, for `K` of at most `k` tests: views in the sense of the library. -/
def joint (obs : T → M → A) (k : ℕ) (K : {K : Finset T // K.card ≤ k}) (m : M) : K.1 → A := fun t => obs t m

/-- Two weights that differ everywhere on a nonempty `S` and have the same totals for fewer than `n` tests at a time:
then `S` has at least `2 ^ n` members.  No cancellation is used. -/
theorem two_pow_le [AddCommMonoid W] (obs : T → M → A) (w w' : M → W) (n : ℕ) : ∀ S : Finset M, S.Nonempty →
    Apart obs S → (∀ m ∈ S, w m ≠ w' m) →
    (∀ K : Finset T, K.card < n → ∀ a, pooled obs S w K a = pooled obs S w' K a) → 2 ^ n ≤ S.card := by
  induction n with
  | zero => intro S h _ _ _; simpa using h.card_pos
  | succ n ih =>
    intro S hS hap hne h
    obtain ⟨x, hx⟩ := hS
    have tot : ∑ m ∈ S, w m = ∑ m ∈ S, w' m := by simpa [pooled] using h ∅ (by simp) (fun t => obs t x)
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_contra! hc
      have : S = {x} := by ext z; simp only [mem_singleton]; exact ⟨hc z, fun e => e ▸ hx⟩
      rw [this] at tot
      exact hne x hx (by simpa using tot)
    obtain ⟨t, ht⟩ : ∃ t, obs t y ≠ obs t x := by
      by_contra! hc; exact hyx (hap y hy x hx hc)
    have part : ∀ z ∈ S, 2 ^ n ≤ (S.filter fun m => obs t m = obs t z).card := by
      intro z hz
      refine ih _ ⟨z, by simp [hz]⟩ (fun m hm m' hm' => hap m (mem_filter.1 hm).1 m' (mem_filter.1 hm').1)
        (fun m hm => hne m (mem_filter.1 hm).1) fun K hK a => ?_
      simp only [pooled, filter_filter]
      by_cases hc : t ∈ K ∧ a t ≠ obs t z
      · have : (S.filter fun m => obs t m = obs t z ∧ ∀ t ∈ K, obs t m = a t) = ∅ :=
          filter_eq_empty_iff.2 fun m _ ⟨h1, h2⟩ => hc.2 ((h2 t hc.1).symm.trans h1)
        rw [this]; simp
      · have e : (S.filter fun m => obs t m = obs t z ∧ ∀ t ∈ K, obs t m = a t) =
            S.filter fun m => ∀ s ∈ insert t K, obs s m = Function.update a t (obs t z) s := by
          refine filter_congr fun m _ => ?_
          rw [forall_mem_insert, Function.update_self]
          refine and_congr_right fun h1 => forall₂_congr fun s hs => ?_
          by_cases hst : s = t
          · subst hst; rw [Function.update_self]
            rw [not_and, not_not] at hc; rw [hc hs]
          · rw [Function.update_of_ne hst]
        rw [e]
        exact h _ ((card_insert_le _ _).trans_lt (by omega)) _
    have hd : Disjoint (S.filter fun m => obs t m = obs t y) (S.filter fun m => obs t m = obs t x) :=
      disjoint_filter.2 fun m _ h1 h2 => ht (h1.symm.trans h2)
    calc 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      _ ≤ _ := Nat.add_le_add (part y hy) (part x hx)
      _ = _ := (card_union_of_disjoint hd).symm
      _ ≤ _ := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- **Weights that cancel**: joint answers to `k` tests at a time determine every weight on fewer than `2 ^ (k + 1)`
members that the tests tell apart. -/
theorem determines_of_card_lt [AddCommMonoid W] [IsCancelAdd W] {obs : T → M → A} {S : Finset M} {k : ℕ}
    (hap : Apart obs S) (h : S.card < 2 ^ (k + 1)) : Determines W obs S k := by
  intro w w' hw
  by_contra! hc
  obtain ⟨x, hx, hne⟩ := hc
  refine absurd ((two_pow_le obs w w' (k + 1) (S.filter fun m => w m ≠ w' m) ⟨x, by simp [hx, hne]⟩
    (fun m hm m' hm' => hap m (mem_filter.1 hm).1 m' (mem_filter.1 hm').1) (fun m hm => (mem_filter.1 hm).2)
    fun K hK a => ?_).trans (card_filter_le _ _)) (by omega)
  have := hw K (by omega) a
  simp only [pooled] at this ⊢
  rw [← sum_filter_add_sum_filter_not _ (fun m => w m ≠ w' m) w,
    ← sum_filter_add_sum_filter_not _ (fun m => w m ≠ w' m) w'] at this
  have e : ∑ m ∈ (S.filter fun m => ∀ t ∈ K, obs t m = a t) with ¬ w m ≠ w' m, w m =
      ∑ m ∈ (S.filter fun m => ∀ t ∈ K, obs t m = a t) with ¬ w m ≠ w' m, w' m :=
    sum_congr rfl fun m hm => not_not.1 (mem_filter.1 hm).2
  rw [e] at this
  rw [filter_comm]
  exact add_right_cancel this

/-- Weights from any commutative monoid are determined where the sets are. -/
theorem determines_of_separates [AddCommMonoid W] {obs : T → M → A} {S : Finset M} {k : ℕ}
    (h : Cascade.Organization.Views.Separates (S : Set M) (joint obs k)) : Determines W obs S k := by
  intro w w' hw m hm
  obtain ⟨K, hK⟩ := (Cascade.Organization.Views.separates_iff_isolating _ _).1 h m hm
  have e : (S.filter fun m' => ∀ t ∈ K.1, obs t m' = obs t m) = {m} := by
    ext m'
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => hK m' h1 (funext fun t => h2 t.1 t.2), by rintro rfl; exact ⟨hm, fun _ _ => rfl⟩⟩
  simpa [pooled, e] using hw K.1 K.2 fun t => obs t m

/-- **Weights that do not cancel** are determined exactly where the sets are. -/
theorem determines_iff_separates [AddCommMonoid W] (hW : ¬ IsCancelAdd W) {obs : T → M → A} {S : Finset M} {k : ℕ} :
    Determines W obs S k ↔ Cascade.Organization.Views.Separates (S : Set M) (joint obs k) := by
  refine ⟨fun h => (Cascade.Organization.Views.separates_iff_isolating _ _).2 fun m hm => ?_, determines_of_separates⟩
  obtain ⟨c, a, b, hc, hab⟩ : ∃ c a b : W, a + c = b + c ∧ a ≠ b := by
    by_contra! hc
    exact hW { add_left_cancel := fun c a b h => hc c a b (by simpa [add_comm] using h)
               add_right_cancel := fun c a b h => hc c a b h }
  by_contra hno
  simp only [Cascade.Organization.Views.Isolates, not_exists, not_forall] at hno
  refine hab ?_
  have := h (fun x => if x = m then a else c) (fun x => if x = m then b else c) (fun K hK r => ?_) m hm
  · simpa using this
  obtain ⟨m', hm', he, hne⟩ := hno ⟨K, hK⟩
  by_cases hr : ∀ t ∈ K, obs t m = r t
  · have h1 : m ∈ S.filter fun x => ∀ t ∈ K, obs t x = r t := mem_filter.2 ⟨hm, hr⟩
    have h2 : m' ∈ (S.filter fun x => ∀ t ∈ K, obs t x = r t).erase m :=
      mem_erase.2 ⟨hne, mem_filter.2 ⟨hm', fun t ht => (congrFun he ⟨t, ht⟩).trans (hr t ht)⟩⟩
    simp only [pooled]
    rw [← add_sum_erase _ _ h1, ← add_sum_erase _ _ h2, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h2]
    simp only [ite_true, ite_eq_right hne, ← add_assoc, hc]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    have : x ≠ m := (mem_erase.1 (mem_erase.1 hx).2).1
    simp [this]
  · refine sum_congr rfl fun x hx => ?_
    have : x ≠ m := by rintro rfl; exact hr (mem_filter.1 hx).2
    simp [this]

theorem separates_of_card_le {obs : T → M → A} {S : Finset M} {k : ℕ} (hap : Apart obs S) (h : S.card ≤ k + 1) :
    Cascade.Organization.Views.Separates (S : Set M) (joint obs k) := by
  refine (Cascade.Organization.Views.separates_iff_isolating _ _).2 fun m hm => ?_
  have hx : ∀ x : M, ∃ t : Option T, x ∈ S → x ≠ m → ∃ s ∈ t, obs s x ≠ obs s m := by
    intro x
    by_cases hx : x ∈ S ∧ x ≠ m
    · obtain ⟨s, hs⟩ : ∃ s, obs s x ≠ obs s m := by
        by_contra! hc; exact hx.2 (hap x hx.1 m hm hc)
      exact ⟨some s, fun _ _ => ⟨s, rfl, hs⟩⟩
    · exact ⟨none, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose f hf using hx
  refine ⟨⟨(S.erase m).biUnion fun x => (f x).toFinset, ?_⟩, fun x hxS he => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ 1 fun x _ => ?_).trans ?_
    · cases f x <;> simp
    · rw [card_erase_of_mem hm]; omega
  · by_contra hne
    obtain ⟨s, hs, hd⟩ := hf x hxS hne
    exact hd (congrFun he ⟨s, mem_biUnion.2 ⟨x, mem_erase.2 ⟨hne, hxS⟩, by simpa using hs⟩⟩)

/-- **Numbers are the easiest weights.** If the totals determine the weights from some monoid with two elements, they
determine integer weights. -/
theorem determines_int [AddCommMonoid W] [Nontrivial W] {obs : T → M → A} {S : Finset M} {k : ℕ}
    (h : Determines W obs S k) : Determines ℤ obs S k := by
  intro w w' hw
  by_contra! hc
  obtain ⟨x, hx, hne⟩ := hc
  obtain ⟨g, hg⟩ := exists_ne (0 : W)
  obtain ⟨μ, hμ, hgcd⟩ := extract_gcd (fun m => w m - w' m) ⟨x, hx⟩
  set G := S.gcd fun m => w m - w' m
  have hG : G ≠ 0 := fun h0 => hne (sub_eq_zero.1 (Finset.gcd_eq_zero_iff.1 h0 x hx))
  have all := h (fun m => (μ m).toNat • g) (fun m => (-μ m).toNat • g) fun K hK a => ?_
  · have hd : ∀ m ∈ S, (addOrderOf g : ℤ) ∣ μ m := fun m hm => by
      have := all m hm
      rcases le_total 0 (μ m) with h0 | h0
      · rw [Int.toNat_of_nonpos (by omega : -μ m ≤ 0), zero_smul] at this
        have := Int.natCast_dvd_natCast.2 (addOrderOf_dvd_of_nsmul_eq_zero this)
        rwa [Int.toNat_of_nonneg h0] at this
      · rw [Int.toNat_of_nonpos h0, zero_smul] at this
        have := Int.natCast_dvd_natCast.2 (addOrderOf_dvd_of_nsmul_eq_zero this.symm)
        rw [Int.toNat_of_nonneg (by omega)] at this
        exact (dvd_neg.1 this)
    have h1 := Finset.dvd_gcd hd
    rw [hgcd] at h1
    exact hg (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 (by exact_mod_cast h1)))
  · have e := hw K hK a
    simp only [pooled] at e ⊢
    rw [← sum_smul, ← sum_smul]
    congr 1
    zify
    rw [← sub_eq_zero, ← sum_sub_distrib] at e ⊢
    refine (mul_eq_zero.1 ((mul_sum _ _ G).trans (Eq.trans (sum_congr rfl fun m hm => ?_) e))).resolve_left hG
    rw [hμ m (mem_filter.1 hm).1]
    congr 1
    omega


/-- For every `N` members that some tests tell apart, `k` tests at a time determine the weights in `W`. -/
def Enough (W : Type) [AddCommMonoid W] (N k : ℕ) : Prop :=
  ∀ (M T A : Type) (obs : T → M → A) (S : Finset M), S.card = N → Apart obs S → Determines W obs S k

private def flip {n r : ℕ} (i : Fin n) : ((Fin n → Bool) ⊕ Fin r) ≃ ((Fin n → Bool) ⊕ Fin r) :=
  Function.Involutive.toPerm (Sum.map (fun x => Function.update x i (!x i)) id) (by rintro (x | j) <;> simp)

private def par {n : ℕ} (x : Fin n → Bool) : ZMod 2 := ∑ i, if x i then 1 else 0

private theorem par_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : par (Function.update x i (!x i)) = par x + 1 := by
  unfold par
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if Function.update x i (!x i) j then (1 : ZMod 2) else 0) =
      ∑ j ∈ univ.erase i, if x j then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
  rw [this, Function.update_self]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  cases x i <;> simp
  · ring
  · linear_combination -h2

theorem not_enough_of_two_pow_le [AddCommMonoid W] [Nontrivial W] {N k : ℕ} (h : 2 ^ (k + 1) ≤ N) : ¬ Enough W N k := by
  intro hE
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  let obs : Fin (k + 1) → (Fin (k + 1) → Bool) ⊕ Fin r → Bool ⊕ Fin r := fun i => Sum.map (fun x => x i) id
  let v : ZMod 2 → (Fin (k + 1) → Bool) ⊕ Fin r → W := fun z => Sum.elim (fun x => if par x = z then a else b) fun _ => a
  have := hE _ _ _ obs univ (by simp) (by
    rintro (x | j) - (y | l) - h
    · exact congrArg _ (funext fun i => Sum.inl_injective (h i))
    · exact absurd (h 0) (by simp [obs])
    · exact absurd (h 0) (by simp [obs])
    · exact congrArg _ (Sum.inr_injective (h 0))) (v 0) (v 1) (fun K hK c => ?_) (.inl fun _ => false) (mem_univ _)
  · simp [v, par] at this; exact hab this
  obtain ⟨i, hi⟩ : ∃ i, i ∉ K := by
    by_contra! hc
    have := card_le_card (fun i _ => hc i : (univ : Finset (Fin (k + 1))) ⊆ K)
    simp at this; omega
  refine sum_equiv (flip i) (fun m => ?_) fun m _ => ?_
  · simp only [mem_filter, mem_univ, true_and]
    refine forall₂_congr fun t ht => ?_
    have hti : t ≠ i := by rintro rfl; exact hi ht
    rcases m with x | j
    · simp [flip, obs, Function.Involutive.toPerm, Function.update_of_ne hti]
    · simp [flip, obs, Function.Involutive.toPerm]
  · rcases m with x | j
    · simp only [flip, v, Function.Involutive.toPerm, Equiv.coe_fn_mk, Sum.map_inl, Sum.elim_inl, par_flip]
      simp
    · simp [flip, v, Function.Involutive.toPerm]

theorem not_enough_of_not_cancel [AddCommMonoid W] (hW : ¬ IsCancelAdd W) {N k : ℕ} (h : k + 1 < N) : ¬ Enough W N k := by
  intro hE
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := hE (Option (Fin n)) (Fin n) Bool (fun i m => decide (m = some i)) univ (by simp) (by
    rintro x - y - h
    rcases x with _ | i
    · rcases y with _ | j
      · rfl
      · simpa using h j
    · simpa [eq_comm] using h i)
  obtain ⟨K, hK⟩ := (Cascade.Organization.Views.separates_iff_isolating _ _).1 ((determines_iff_separates hW).1 this) none (by simp)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ K.1 := by
    by_contra! hc
    have h1 := card_le_card (fun i _ => hc i : (univ : Finset (Fin n)) ⊆ K.1)
    have := K.2
    simp at h1; omega
  have := hK (some i) (by simp) (funext fun t => by
    have : i ≠ t.1 := by rintro rfl; exact hi t.2
    simp [joint, this])
  cases this

/-- **The dichotomy.** -/
theorem enough_iff [AddCommMonoid W] [Nontrivial W] (N k : ℕ) :
    (IsCancelAdd W → (Enough W N k ↔ N < 2 ^ (k + 1))) ∧ (¬ IsCancelAdd W → (Enough W N k ↔ N ≤ k + 1)) :=
  ⟨fun _ => ⟨fun h => not_le.1 fun h' => not_enough_of_two_pow_le h' h,
      fun h _ _ _ _ _ hS hap => determines_of_card_lt hap (hS ▸ h)⟩,
    fun hW => ⟨fun h => not_lt.1 fun h' => not_enough_of_not_cancel hW h' h,
      fun h _ _ _ _ _ hS hap => determines_of_separates (separates_of_card_le hap (hS ▸ h))⟩⟩

/-- The exact condition for one family of tests depends on the group, though the worst case does not: on the four even
triples of bits, one test at a time determines numbers and does not determine parities. -/
theorem tetrahedron :
    let obs : Fin 3 → Fin 4 → Bool := fun t m => (![![false, true, true, false], ![false, true, false, true], ![false, false, true, true]] : Fin 3 → Fin 4 → Bool) t m
    Determines ℤ obs univ 1 ∧ ¬ Determines (ZMod 2) obs univ 1 := by
  intro obs
  constructor
  · intro w w' h m _
    have h0 := h ∅ (by simp) fun _ => true
    have h1 := h {0} (by simp) fun _ => true
    have h2 := h {1} (by simp) fun _ => true
    have h3 := h {2} (by simp) fun _ => true
    simp [pooled, obs, sum_filter, Fin.sum_univ_succ] at h0 h1 h2 h3
    fin_cases m <;> simp <;> omega
  · intro h
    have := h (fun _ => 1) (fun _ => 0) (fun K hK a => ?_) 0 (mem_univ _)
    · exact absurd this (by decide)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with h | h
      · rw [card_eq_zero.1 h]; simp [pooled]; decide
      · obtain ⟨t, rfl⟩ := card_eq_one.1 h
        cases ha : a t <;> fin_cases t <;> simp [pooled, obs, sum_filter, Fin.sum_univ_succ] at ha ⊢ <;> simp [ha] <;> decide

open Cascade.Inquiry.DisturbingTests.AdaptivePlans (after) in
/-- **Bags of states.** In a machine with `N < 2 ^ (k + 1)` states, no two with the same future answers, the joint
counts for every `k` words shorter than `N` determine how many copies of each state there are. -/
theorem bag_of_states {C : Type} [Fintype M] [AddCommMonoid W] [IsCancelAdd W] (δ : C → M → M) (q : M → A) {k : ℕ}
    (hN : Fintype.card M < 2 ^ (k + 1)) (hq : ∀ m m', (∀ w, q (after δ w m) = q (after δ w m')) → m = m') :
    Determines W (fun (w : {w : List C // w.length < Fintype.card M}) m => q (after δ w.1 m)) univ k :=
  determines_of_card_lt (fun m _ m' _ h => hq m m' fun w =>
    Cascade.Dynamics.FutureEquivalence.fut_of_short_words (act := fun s c => δ c s) (obs := q) (Ω := Set.univ)
      (fun w hw _ => h ⟨w, by rwa [Nat.card_eq_fintype_card] at hw⟩) w fun _ _ => trivial) (by simpa using hN)

end SuffM7
#print axioms SuffM7.enough_iff
#print axioms SuffM7.determines_iff_separates
#print axioms SuffM7.determines_of_card_lt
#print axioms SuffM7.determines_int
#print axioms SuffM7.determines_of_separates
#print axioms SuffM7.tetrahedron
#print axioms SuffM7.bag_of_states
