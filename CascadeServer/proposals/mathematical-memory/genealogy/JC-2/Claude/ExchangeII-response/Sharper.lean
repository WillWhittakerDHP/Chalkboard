import ShortLists
import E1
/-! Codex's refinement (Reader 2, comment 8134322611): with `m` the least size of an image, `(n-m) C(n,2) + (m-1)(n-1)` operations are enough. -/
set_option autoImplicit false
namespace Successor
open Acts
variable {E X O : Type} {read : E → X → O} {eff : E → X → X}

/-- Nothing left by `w` can still be brought together. -/
def Final (eff : E → X → X) (F : Finset X) (w : List E) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, after eff w x ≠ after eff w y → ∀ u, after eff u (after eff w x) ≠ after eff u (after eff w y)

theorem merge [DecidableEq X] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) : ∃ w : List E,
    w.length ≤ (F.card - (F.image (after eff w)).card) * F.card.choose 2 ∧ Final eff F w := by
  have mem (w : List E) {x : X} (hx : x ∈ F) : after eff w x ∈ F :=
    after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) w hx
  have key : ∀ k w, (F.image (after eff w)).card ≤ k → w.length ≤ (F.card - (F.image (after eff w)).card) * F.card.choose 2 →
      ∃ w : List E, w.length ≤ (F.card - (F.image (after eff w)).card) * F.card.choose 2 ∧ Final eff F w := by
    intro k
    induction k with
    | zero =>
      intro w hk hl
      refine ⟨w, hl, fun x hx => ?_⟩
      have := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem (after eff w) hx⟩; omega
    | succ k ih =>
      intro w hk hl
      by_cases hd : Final eff F w
      · exact ⟨w, hl, hd⟩
      simp only [Final] at hd; push Not at hd
      obtain ⟨x, hx, y, hy, hne, u, hu⟩ := hd
      obtain ⟨v, hv, h⟩ := short_pair (read := fun _ _ => ()) hF (mem w hx) (mem w hy) hne fun h => (h u).2 hu
      have h : after eff v (after eff w x) = after eff v (after eff w y) := h.resolve_left fun k => k (by
        clear * -; induction v generalizing x y w with
        | nil => rfl
        | cons e v ih => have := ih (w ++ [e]) (x := x) (y := y); simpa [readings, after_append, after_cons, after_nil] using this)
      have lt : (F.image (after eff (w ++ v))).card < (F.image (after eff w)).card :=
        (card_image_le_of (F := F) (f := after eff w) (g := after eff (w ++ v)) fun a _ b _ e => by rw [after_append, after_append, e]).2
          ⟨x, hx, y, hy, hne, by rw [after_append, after_append, h]⟩
      have le : (F.image (after eff w)).card ≤ F.card := Finset.card_image_le
      refine ih (w ++ v) (by omega) ?_
      rw [List.length_append]
      calc w.length + v.length ≤ (F.card - (F.image (after eff w)).card) * F.card.choose 2 + F.card.choose 2 := Nat.add_le_add hl hv
        _ = (F.card - (F.image (after eff w)).card + 1) * F.card.choose 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact key F.card [] Finset.card_image_le (by simp)

/-- Two states of a closed set that some list tells apart are told apart by one of at most `n - 1` operations. -/
theorem tell {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {x y : X} (hx : x ∈ F) (hy : y ∈ F) (h : ¬ Twins read eff x y) :
    ∃ v : List E, v.length ≤ F.card - 1 ∧ readings read eff v x ≠ readings read eff v y := by
  classical
  let st : E → F → F := fun e z => ⟨eff e z, hF e z z.2⟩
  let q : F → E → O := fun z e => read e z
  have run : ∀ (w : List E) (z : F), ((E1.run st w z : F) : X) = after eff w z := by
    intro w; induction w with
    | nil => exact fun _ => rfl
    | cons e w ih => exact fun z => ih (st e z)
  -- a first difference in the readings is a difference in what can be read next
  have first : ∀ (u : List E) (a b : F), readings read eff u a ≠ readings read eff u b → ∃ s, q (E1.run st s a) ≠ q (E1.run st s b) := by
    intro u; induction u with
    | nil => exact fun a b h => (h rfl).elim
    | cons e u ih =>
      intro a b h
      by_cases k : read e a = read e b
      · obtain ⟨s, hs⟩ := ih (st e a) (st e b) (by simpa [readings, k, st] using h)
        exact ⟨e :: s, hs⟩
      · exact ⟨[], fun he => k (congrFun he e)⟩
  simp only [Twins, not_forall] at h
  obtain ⟨u, hu⟩ := h
  have hd := first u ⟨x, hx⟩ ⟨y, hy⟩ hu
  let k := (Set.range q).ncard
  have two : 2 ≤ k := by
    obtain ⟨s, hs⟩ := hd
    exact (Set.one_lt_ncard (Set.finite_range q)).2 ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hs⟩
  obtain ⟨s, hl, hs⟩ := E1.distinguish_bound st q (k := k) rfl hd
  obtain ⟨e, he⟩ := Function.ne_iff.1 hs
  rw [Fintype.card_coe] at hl
  have kn : k ≤ F.card := by
    have := Set.ncard_image_le (f := q) (Set.finite_univ (α := F))
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at this
  refine ⟨s ++ [e], by simp; omega, fun hr => he ?_⟩
  have := (readings_append_inj hr).2
  simpa [readings, q, run] using this

/-- After few further operations, whatever still has one record can never be told apart. -/
theorem separate [DecidableEq X] {F U : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hU : U ⊆ F) : ∃ w : List E,
    w.length ≤ (U.card - 1) * (F.card - 1) ∧ ∀ x ∈ U, ∀ y ∈ U, readings read eff w x = readings read eff w y →
      Twins read eff (after eff w x) (after eff w y) := by
  classical
  have mem (w : List E) {x : X} (hx : x ∈ U) : after eff w x ∈ F :=
    after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) w (hU hx)
  let a : List E → ℕ := fun w => (U.image (readings read eff w)).card
  have key : ∀ k w, U.card ≤ a w + k → ∃ v : List E, v.length ≤ k * (F.card - 1) ∧ ∀ x ∈ U, ∀ y ∈ U,
      readings read eff (w ++ v) x = readings read eff (w ++ v) y → Twins read eff (after eff (w ++ v) x) (after eff (w ++ v) y) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      refine ⟨[], by simp, fun x hx y hy hr => ?_⟩
      rw [List.append_nil] at hr
      rw [Finset.card_image_iff.1 (le_antisymm Finset.card_image_le hw) hx hy hr]
      exact fun _ => rfl
    | succ k ih =>
      intro w hw
      by_cases hd : ∀ x ∈ U, ∀ y ∈ U, readings read eff w x = readings read eff w y → Twins read eff (after eff w x) (after eff w y)
      · exact ⟨[], by simp, by simpa using hd⟩
      push Not at hd
      obtain ⟨x, hx, y, hy, hr, hn⟩ := hd
      obtain ⟨v, hv, h⟩ := tell hF (mem w hx) (mem w hy) hn
      have := (card_image_le_of (F := U) (f := readings read eff (w ++ v)) (g := readings read eff w)
        fun x _ y _ h => (readings_append_inj h).1).2 ⟨x, hx, y, hy, fun h' => h (readings_append_inj h').2, hr⟩
      obtain ⟨v', hv', h'⟩ := ih (w ++ v) (by simp only [a] at *; omega)
      refine ⟨v ++ v', ?_, by simpa using h'⟩
      rw [List.length_append, Nat.succ_mul]; omega
  obtain rfl | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · exact ⟨[], by simp, by simp⟩
  · obtain ⟨v, hv, h⟩ := key (U.card - 1) [] (by
      have : 0 < a [] := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hx⟩
      omega)
    exact ⟨v, hv, by simpa using h⟩

/-- **Codex's bound.** `m` is the least number of states any list can leave; one list settles for good everything a strategy can. -/
theorem one_list_sharper [DecidableEq X] (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) : ∃ (m : ℕ) (w : List E), (∀ u, m ≤ (F.image (after eff u)).card) ∧ (F.image (after eff w)).card = m ∧
      w.length ≤ (F.card - m) * F.card.choose 2 + (m - 1) * (F.card - 1) ∧
      ∀ I : Set (Set X), Down I → Win (exact read eff) (ForGood eff I) (F : Set X) → ListSettles read eff F (ForGood eff I) w := by
  classical
  have mem (w : List E) {x : X} (hx : x ∈ F) : after eff w x ∈ F :=
    after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) w hx
  obtain ⟨w₁, l₁, f₁⟩ := merge hF
  have hU : F.image (after eff w₁) ⊆ F := Finset.image_subset_iff.2 fun x hx => mem w₁ hx
  obtain ⟨w₂, l₂, t₂⟩ := separate (read := read) hF hU
  have injU (u : List E) : Set.InjOn (after eff u) (F.image (after eff w₁) : Finset X) := by
    rintro _ hx _ hy h
    obtain ⟨x, kx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, ky, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    by_contra hne; exact f₁ x kx y ky hne u h
  have cardU (u : List E) : (F.image (after eff (w₁ ++ u))).card = (F.image (after eff w₁)).card := by
    rw [← Finset.card_image_of_injOn (injU u), Finset.image_image]
    congr 1; ext z; simp [after_append]
  refine ⟨(F.image (after eff w₁)).card, w₁ ++ w₂, fun u => ?_, cardU w₂, ?_, fun I hI h o => ?_⟩
  · rw [← Finset.card_image_of_injOn (injU u)]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_image_of_mem _ (hU hy)
  · rw [List.length_append]; exact Nat.add_le_add l₁ l₂
  -- `V`: all the list can leave
  let V : Set X := after eff (w₁ ++ w₂) '' (F : Set X)
  have injV (u : List E) : Set.InjOn (after eff u) V := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    simp only [← after_append, List.append_assoc] at he
    simp only [after_append w₁] at he ⊢
    exact congrArg _ (injU (w₂ ++ u) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)) he)
  have hVF : V ⊆ F := by rintro _ ⟨x, hx, rfl⟩; exact mem _ hx
  let B : Set X := post (lists read eff) (w₁ ++ w₂) o F
  have hB : ∀ z ∈ B, ∃ x ∈ F, readings read eff (w₁ ++ w₂) x = o ∧ after eff (w₁ ++ w₂) x = z := by
    rintro z ⟨x, hx, hr, he⟩; exact ⟨x, hx, hr, he⟩
  have hBV : B ⊆ V := fun z hz => by obtain ⟨x, hx, -, rfl⟩ := hB z hz; exact ⟨x, hx, rfl⟩
  have tw : ∀ y ∈ B, ∀ z ∈ B, Twins read eff y z := by
    intro y hy z hz
    obtain ⟨a, ha, ra, rfl⟩ := hB y hy
    obtain ⟨b, hb, rb, rfl⟩ := hB z hz
    rw [after_append, after_append]
    exact t₂ _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) (readings_append_inj (ra.trans rb.symm)).2
  obtain ⟨v, hv⟩ : ∃ v, after eff v '' B ∈ ForGood eff I := by
    obtain hB0 | hB1 := B.eq_empty_or_nonempty
    · obtain ⟨a, ha⟩ := hn
      obtain ⟨v, hv⟩ := list_of_win_twins hI rfl h {a} (by simpa using ha) ⟨a, rfl⟩ (by rintro _ rfl _ rfl u; rfl)
      exact ⟨v, by rw [hB0, Set.image_empty]; exact forGood_down hI (Set.empty_subset _) hv⟩
    · exact list_of_win_twins hI rfl h B (hBV.trans hVF) hB1 tw
  -- the list `v ++ w` permutes `V`, so some power of it does nothing there
  let u := v ++ (w₁ ++ w₂)
  have maps : Set.MapsTo (after eff u) V V := fun y hy => ⟨after eff v y, mem _ (hVF hy), (after_append _ _ _).symm⟩
  have fV : V.Finite := F.finite_toSet.subset hVF
  have pw : ∀ (n : ℕ) (x : X), after eff (List.replicate n u).flatten x = (after eff u)^[n] x := by
    intro n; induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro x; rw [List.replicate_succ, List.flatten_cons, after_append, ih]; rfl
  obtain ⟨n, hn0, hper⟩ : ∃ n, 0 < n ∧ ∀ x ∈ V, (after eff u)^[n] x = x := by
    have := fV.to_subtype
    let g : V → V := maps.restrict _ _ _
    have hg : Function.Injective g := maps.restrict_inj.2 (injV u)
    let e : Equiv.Perm V := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
    have := Fintype.ofFinite V
    refine ⟨orderOf e, orderOf_pos e, fun x hx => ?_⟩
    have h1 : (e ^ orderOf e) ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [pow_orderOf_eq_one]; rfl
    have h2 : ∀ (n : ℕ) (z : V), (((e ^ n) z : V) : X) = (after eff u)^[n] z := by
      intro n; induction n with
      | zero => exact fun _ => rfl
      | succ n ih => intro z; rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]; rfl
    rw [← h2 _ ⟨x, hx⟩, h1]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  have back : after eff ((w₁ ++ w₂) ++ (List.replicate n u).flatten) '' (after eff v '' B) = B := by
    rw [← image_append]
    refine (Set.image_congr fun x hx => ?_).trans (Set.image_id B)
    have := hper x (hBV hx)
    rw [← pw, List.replicate_succ, List.flatten_cons] at this
    simpa [u, List.append_assoc] using this
  change B ∈ _
  rw [← back]; exact forGood_after hv _
end Successor
#print axioms Successor.one_list_sharper
