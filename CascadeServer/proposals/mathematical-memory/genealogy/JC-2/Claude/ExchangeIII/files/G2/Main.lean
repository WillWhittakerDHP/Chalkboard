import Sharper
import CascadeMemory.State.Observation.ForgettingWords
/-! G2.  One list for every question: what the undecided states leave no room for. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace G2
open Acts Successor
variable {E X O : Type} {read : E → X → O} {eff : E → X → X}

/-! ## 0. The end of the proof of `one_list_sharper`, on its own: any merging list followed by any separating list -/

theorem mem_after {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (w : List E) {x : X} (hx : x ∈ F) : after eff w x ∈ F :=
  after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) w hx

theorem final_injOn [DecidableEq X] {F : Finset X} {w₁ : List E} (f₁ : Final eff F w₁) (u : List E) :
    Set.InjOn (after eff u) (F.image (after eff w₁) : Finset X) := by
  rintro _ hx _ hy h
  obtain ⟨x, kx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  obtain ⟨y, ky, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  by_contra hne; exact f₁ x kx y ky hne u h

/-- A final list leaves as few states as any list. -/
theorem final_least [DecidableEq X] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {w₁ : List E} (f₁ : Final eff F w₁)
    (u : List E) : (F.image (after eff w₁)).card ≤ (F.image (after eff u)).card := by
  rw [← Finset.card_image_of_injOn (final_injOn f₁ u)]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact Finset.mem_image_of_mem _ (mem_after hF w₁ hx)

theorem card_after [DecidableEq X] {F : Finset X} {w₁ : List E} (f₁ : Final eff F w₁) (u : List E) :
    (F.image (after eff (w₁ ++ u))).card = (F.image (after eff w₁)).card := by
  rw [← Finset.card_image_of_injOn (final_injOn f₁ u), Finset.image_image]
  congr 1; ext z; simp [after_append]

/-- `w₂` tells apart whatever in `U` can still be told apart after it. -/
def Separates (read : E → X → O) (eff : E → X → X) (U : Finset X) (w₂ : List E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, readings read eff w₂ x = readings read eff w₂ y → Twins read eff (after eff w₂ x) (after eff w₂ y)

theorem settles_of_complete [DecidableEq X] {F : Finset X} (hn : F.Nonempty) (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F)
    {w₁ w₂ : List E} (f₁ : Final eff F w₁) (t₂ : Separates read eff (F.image (after eff w₁)) w₂)
    (I : Set (Set X)) (hI : Down I) (h : Win (exact read eff) (ForGood eff I) (F : Set X)) :
    ListSettles read eff F (ForGood eff I) (w₁ ++ w₂) := by
  intro o
  have mem (w : List E) {x : X} (hx : x ∈ F) : after eff w x ∈ F := mem_after hF w hx
  have injU := final_injOn f₁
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

/-! ## 1. Operations whose effects can be postponed: one operation at a time merges, and the rest stays closed -/

/-- What `f` does after `e` could have been done before `e` (by some list). Commuting operations and permutations are the extremes. -/
def Later (eff : E → X → X) (F : Finset X) : Prop := ∀ e f, ∀ x ∈ F, ∃ u, eff f (eff e x) = eff e (after eff u x)

theorem later_of_comm {F : Finset X} (h : ∀ e f, ∀ x ∈ F, eff f (eff e x) = eff e (eff f x)) : Later eff F :=
  fun e f x hx => ⟨[f], h e f x hx⟩

theorem later_of_perm {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hi : ∀ e, Set.InjOn (eff e) F) : Later eff F := by
  classical
  intro e f x hx
  -- the states reachable from `e x` are mapped by `e` one-to-one into themselves, hence onto themselves
  let A : Finset X := F.filter fun y => ∃ u, after eff u (eff e x) = y
  have hA : A.image (eff e) = A := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn ((hi e).mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))).ge
    refine Finset.image_subset_iff.2 fun y hy => ?_
    obtain ⟨hy, u, rfl⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hF e _ hy, u ++ [e], after_append _ _ _⟩
  have : eff f (eff e x) ∈ A.image (eff e) := by
    rw [hA]; exact Finset.mem_filter.2 ⟨hF f _ (hF e x hx), [f], rfl⟩
  obtain ⟨y, hy, h⟩ := Finset.mem_image.1 this
  obtain ⟨-, u, rfl⟩ := Finset.mem_filter.1 hy
  exact ⟨e :: u, h.symm⟩

section Later
variable [DecidableEq X] {F : Finset X}

/-- Whatever a list leaves is closed. -/
theorem image_closed (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) (w : List E) :
    ∀ e, ∀ x ∈ F.image (after eff w), eff e x ∈ F.image (after eff w) := by
  induction w using List.reverseRecOn with
  | nil => simpa [after] using hF
  | append_singleton w a ih =>
    have ha : F.image (after eff (w ++ [a])) = (F.image (after eff w)).image (eff a) := by
      rw [Finset.image_image]; exact Finset.image_congr fun x _ => after_append _ _ _
    rw [ha]
    intro e z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have hyF : y ∈ F := by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact mem_after hF w hx
    obtain ⟨u, hu⟩ := hL a e y hyF
    rw [hu]; exact Finset.mem_image_of_mem _ (mem_after ih u hy)

theorem image_snoc (w : List E) (a : E) : F.image (after eff (w ++ [a])) = (F.image (after eff w)).image (eff a) := by
  rw [Finset.image_image]; exact Finset.image_congr fun x _ => after_append _ _ _

theorem image_snoc_subset (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) (w : List E) (a : E) :
    F.image (after eff (w ++ [a])) ⊆ F.image (after eff w) := by
  rw [image_snoc]; exact Finset.image_subset_iff.2 fun x hx => image_closed hF hL w a x hx

/-- If no single operation merges anything more, no list does. -/
theorem final_of_single (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) {w : List E}
    (h : ∀ e, Set.InjOn (eff e) (F.image (after eff w) : Finset X)) : Final eff F w := by
  have key : ∀ (u : List E), ∀ a ∈ F.image (after eff w), ∀ b ∈ F.image (after eff w), after eff u a = after eff u b → a = b := by
    intro u; induction u with
    | nil => exact fun a _ b _ h => h
    | cons e u ih =>
      intro a ha b hb k
      exact h e (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (ih _ (image_closed hF hL w e a ha) _ (image_closed hF hL w e b hb) k)
  exact fun x hx y hy hne u hu => hne (key u _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) hu)

/-- **Generation 1.** `n - m` operations do all the merging, and what is left is a closed set. -/
theorem merge_later (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) :
    ∃ w : List E, w.length ≤ F.card - (F.image (after eff w)).card ∧ Final eff F w := by
  have key : ∀ k (w : List E), (F.image (after eff w)).card ≤ k → w.length ≤ F.card - (F.image (after eff w)).card →
      ∃ w : List E, w.length ≤ F.card - (F.image (after eff w)).card ∧ Final eff F w := by
    intro k
    induction k with
    | zero => exact fun w hk hl => ⟨w, hl, fun x hx => by
        have := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem (after eff w) hx⟩; omega⟩
    | succ k ih =>
      intro w hk hl
      by_cases h : ∀ e, Set.InjOn (eff e) (F.image (after eff w) : Finset X)
      · exact ⟨w, hl, final_of_single hF hL h⟩
      push Not at h
      obtain ⟨e, he⟩ := h
      have lt : (F.image (after eff (w ++ [e]))).card < (F.image (after eff w)).card := by
        rw [image_snoc]
        exact lt_of_le_of_ne Finset.card_image_le fun h => he (Finset.card_image_iff.1 h)
      have : (F.image (after eff w)).card ≤ F.card := Finset.card_image_le
      exact ih (w ++ [e]) (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
  exact key F.card [] Finset.card_image_le (by simp)

/-! ### A list that merges without knowing the effects -/

theorem count_or_inj [DecidableEq E] (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) (e : E) (w : List E) :
    w.count e + (F.image (after eff w)).card ≤ F.card ∨ Set.InjOn (eff e) (F.image (after eff w) : Finset X) := by
  induction w using List.reverseRecOn with
  | nil => left; simpa using Finset.card_image_le
  | append_singleton w a ih =>
    have sub := image_snoc_subset hF hL w a
    by_cases hi : Set.InjOn (eff e) (F.image (after eff w) : Finset X)
    · exact .inr (hi.mono (Finset.coe_subset.2 sub))
    have ih := ih.resolve_right hi
    left
    by_cases hae : a = e
    · subst hae
      have lt : (F.image (after eff (w ++ [a]))).card < (F.image (after eff w)).card := by
        rw [image_snoc]
        exact lt_of_le_of_ne Finset.card_image_le fun h => hi (Finset.card_image_iff.1 h)
      simp only [List.count_append, List.count_singleton_self]; omega
    · have := Finset.card_le_card sub
      simp only [List.count_append, List.count_singleton, beq_iff_eq, hae, ite_false]; omega

/-- **Generation 1, branch.** Any list in which every operation occurs `n - 1` times has done all the merging, in whatever order
and whatever the effects are. -/
theorem blind [DecidableEq E] (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) {w : List E}
    (hw : ∀ e, F.card - 1 ≤ w.count e) : Final eff F w := by
  refine final_of_single hF hL fun e => (count_or_inj hF hL e w).elim (fun h => ?_) id
  have : (F.image (after eff w)).card ≤ 1 := by have := hw e; omega
  exact fun x hx y hy _ => Finset.card_le_one.1 this x hx y hy
end Later

/-- `n - 1` is needed for every operation, already among commuting ones; so the lists that serve all commuting systems are known. -/
theorem blind_iff [DecidableEq E] (n : ℕ) (w : List E) :
    (∀ eff : E → Fin n → Fin n, (∀ e f x, eff f (eff e x) = eff e (eff f x)) → Final eff Finset.univ w) ↔ ∀ e, n - 1 ≤ w.count e := by
  constructor
  · intro h a
    by_contra hc
    push Not at hc
    let g : E → Fin n → Fin n := fun e x => if e = a then ⟨x - 1, by omega⟩ else x
    have hg (w : List E) : ∀ x, ((after g w x : Fin n) : ℕ) = x - w.count a := by
      induction w with
      | nil => intro x; rfl
      | cons e w ih =>
        intro x
        rw [show after g (e :: w) x = after g w (g e x) from rfl, ih]
        by_cases hea : e = a
        · subst hea; simp [g]; omega
        · simp [g, hea]
    have := h g (fun e f x => by by_cases h1 : e = a <;> by_cases h2 : f = a <;> simp [g, h1, h2])
      ⟨n - 1, by omega⟩ (Finset.mem_univ _) ⟨0, by omega⟩ (Finset.mem_univ _)
      (fun k => by have := congrArg Fin.val k; rw [hg, hg] at this; simp at this; omega) (List.replicate n a)
    exact this (Fin.ext (by rw [hg, hg, hg, hg]; simp; omega))
  · intro h eff hc
    exact blind (fun _ _ _ => Finset.mem_univ _) (later_of_comm fun e f x _ => hc e f x) (by simpa using h)

/-- Without `Later` no number of occurrences is enough. -/
theorem counts_fail : ∃ eff : Bool → Fin 3 → Fin 3, ∀ N, ¬ Final eff Finset.univ (List.replicate N true ++ List.replicate N false) := by
  let eff : Bool → Fin 3 → Fin 3 := fun e => if e then ![0, 2, 1] else ![0, 0, 2]
  have t : ∀ N x, after eff (List.replicate N true) x = x ∨ after eff (List.replicate N true) x = eff true x := by
    intro N; induction N with
    | zero => exact fun x => .inl rfl
    | succ N ih =>
      intro x
      have e : after eff (List.replicate (N+1) true) x = after eff (List.replicate N true) (eff true x) := rfl
      rw [e]
      rcases ih (eff true x) with h | h
      · exact .inr h
      · left; rw [h]; exact (show ∀ x, eff true (eff true x) = x by decide) x
  have f : ∀ N, after eff (List.replicate N false) 0 = 0 ∧ after eff (List.replicate N false) 2 = 2 := by
    intro N; induction N with
    | zero => exact ⟨rfl, rfl⟩
    | succ N ih => exact ih
  refine ⟨eff, fun N h => ?_⟩
  have t0 : after eff (List.replicate N true) 0 = 0 := (t N 0).elim id id
  obtain ⟨x, hx⟩ : ∃ x, after eff (List.replicate N true) x = 2 := by
    rcases t N 2 with h2 | h2
    · exact ⟨2, h2⟩
    · rcases t N 1 with h1 | h1
      · exfalso
        have i : Function.Injective (after eff (List.replicate N true)) := by
          clear * -
          induction N with
          | zero => exact fun _ _ h => h
          | succ N ih => exact fun a b h => (show Function.Injective (eff true) by decide) (ih h)
        exact absurd (i (h1.trans (h2.trans (by decide)).symm)) (by decide)
      · exact ⟨1, h1⟩
  have a0 : after eff (List.replicate N true ++ List.replicate N false) 0 = 0 := by rw [after_append, t0, (f N).1]
  have ax : after eff (List.replicate N true ++ List.replicate N false) x = 2 := by rw [after_append, hx, (f N).2]
  refine h 0 (Finset.mem_univ _) x (Finset.mem_univ _) (by rw [a0, ax]; decide) [true, false] ?_
  rw [a0, ax]; decide

/-! ## 2. Telling apart: classes already told apart leave no room for a long wait -/

/-- States `φ i` in a closed set of `n`, no two the same, coloured by `κ`. If two of one colour can be told apart, then two of one
colour are told apart by a list no longer than the number of colours plus the number of states that are no `φ i`. -/
theorem near {I C : Type} [DecidableEq C] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {U : Finset I} {φ : I → X}
    (hφ : ∀ i ∈ U, φ i ∈ F) (inj : Set.InjOn φ U) (κ : I → C)
    (h : ∃ i ∈ U, ∃ j ∈ U, κ i = κ j ∧ ¬ Twins read eff (φ i) (φ j)) :
    ∃ i ∈ U, ∃ j ∈ U, κ i = κ j ∧ ∃ v : List E, v.length ≤ (U.image κ).card + (F.card - U.card) ∧
      readings read eff v (φ i) ≠ readings read eff v (φ j) := by
  classical
  let st : E → F → F := fun e z => ⟨eff e z, hF e z z.2⟩
  let q : F → E → O := fun z e => read e z
  have run : ∀ (w : List E) (z : F), ((E1.run st w z : F) : X) = after eff w z := by
    intro w; induction w with
    | nil => exact fun _ => rfl
    | cons e w ih => exact fun z => ih (st e z)
  have first : ∀ (u : List E) (a b : F), readings read eff u a ≠ readings read eff u b →
      ∃ s, q (E1.run st s a) ≠ q (E1.run st s b) := by
    intro u; induction u with
    | nil => exact fun a b h => (h rfl).elim
    | cons e u ih =>
      intro a b h
      by_cases k : read e a = read e b
      · obtain ⟨s, hs⟩ := ih (st e a) (st e b) (by simpa [readings, k, st] using h)
        exact ⟨e :: s, hs⟩
      · exact ⟨[], fun he => k (congrFun he e)⟩
  obtain ⟨i, hi, j, hj, hc, hn⟩ := h
  simp only [Twins, not_forall] at hn
  obtain ⟨u, hu⟩ := hn
  obtain ⟨s, hs⟩ := first u ⟨φ i, hφ i hi⟩ ⟨φ j, hφ j hj⟩ hu
  by_contra hno
  push Not at hno
  set r := (U.image κ).card + (F.card - U.card) with hr
  have rpos : 0 < (U.image κ).card := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem κ hi⟩
  -- one colour, one class of `E (r-1)`
  have same : ∀ a (ha : a ∈ U) b (hb : b ∈ U), κ a = κ b → E1.E st q (r - 1) ⟨φ a, hφ a ha⟩ ⟨φ b, hφ b hb⟩ := by
    intro a ha b hb hab s hs
    funext e
    have := hno a ha b hb hab (s ++ [e]) (by simp; omega)
    have := (readings_append_inj this).2
    simpa [readings, q, run] using this
  have classes : Nat.card (Quotient (E1.E st q (r - 1))) ≤ r := by
    let mk : F → Quotient (E1.E st q (r - 1)) := Quotient.mk _
    let V : Finset F := U.attach.image fun a : {i // i ∈ U} => ⟨φ a, hφ a a.2⟩
    have hV : V.card = U.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      exact fun a b hab => Subtype.ext (inj a.2 b.2 (congrArg Subtype.val hab))
    have h1 : (V.image mk).card ≤ (U.image κ).card := by
      rw [Finset.image_image]
      have := (card_image_le_of (F := U.attach) (f := fun a : {i // i ∈ U} => κ a) (g := mk ∘ fun a : {i // i ∈ U} => (⟨φ a, hφ a a.2⟩ : F))
        fun a _ b _ hab => Quotient.sound (same a a.2 b b.2 hab)).1
      refine this.trans (Finset.card_le_card fun c hc => ?_)
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image_of_mem κ a.2
    have h2 : (Vᶜ.image mk).card ≤ F.card - U.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_compl, hV, Fintype.card_coe]
    have h3 : Finset.univ = V.image mk ∪ Vᶜ.image mk := by
      ext c; obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      simp only [Finset.mem_univ, true_iff, ← Finset.image_union, Finset.union_compl]
      exact Finset.mem_image_of_mem mk (Finset.mem_univ z)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h3]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have two : 2 ≤ (Set.range q).ncard :=
    (Set.one_lt_ncard (Set.finite_range q)).2 ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hs⟩
  have stable : ∀ x y, E1.E st q (r - 1) x y → E1.E st q (r - 1 + 1) x y := by
    rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
    · -- one class only: everything reads the same
      exfalso
      have one : Nat.card (Quotient (E1.E st q (r - 1))) ≤ 1 := by omega
      have := (Finite.card_le_one_iff_subsingleton).1 one
      exact hs ((Quotient.exact (Subsingleton.elim (Quotient.mk (E1.E st q (r-1)) (E1.run st s ⟨φ i, hφ i hi⟩))
        (Quotient.mk _ (E1.run st s ⟨φ j, hφ j hj⟩)))) [] (by simp))
    · obtain ⟨t, ht⟩ : ∃ t, r - 1 = t + 1 := ⟨r - 2, by omega⟩
      rw [ht] at classes ⊢
      rcases E1.card_growth st q t with h | h
      · exact E1.E_stable st q h
      · omega
  exact hs (E1.E_stable_all st q stable s.length _ _ (same i hi j hj hc) s (by omega))

/-- Separating `m` states that no list brings together, among `n` in all. -/
theorem separate_sharp [DecidableEq X] {F U : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hU : U ⊆ F)
    (inj : ∀ u, Set.InjOn (after eff u) U) :
    ∃ w : List E, w.length ≤ (U.card - 1) * (F.card - U.card) + U.card.choose 2 ∧ Separates read eff U w := by
  classical
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨[], by simp, by simp [Separates]⟩
  let a : List E → ℕ := fun w => (U.image (readings read eff w)).card
  have pos (w) : 0 < a w := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hx₀⟩
  have le (w) : a w ≤ U.card := Finset.card_image_le
  have mono {s t : ℕ} (h : s ≤ t) : (s - 1) * (F.card - U.card) + s.choose 2 ≤ (t - 1) * (F.card - U.card) + t.choose 2 :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.choose_le_choose 2 h)
  have key : ∀ k w, U.card ≤ a w + k → w.length ≤ (a w - 1) * (F.card - U.card) + (a w).choose 2 →
      ∃ w : List E, w.length ≤ (U.card - 1) * (F.card - U.card) + U.card.choose 2 ∧ Separates read eff U w := by
    intro k
    induction k with
    | zero =>
      intro w hk hl
      refine ⟨w, hl.trans (mono (le w)), fun x hx y hy hr => ?_⟩
      rw [Finset.card_image_iff.1 (le_antisymm Finset.card_image_le hk) hx hy hr]
      exact fun _ => rfl
    | succ k ih =>
      intro w hk hl
      by_cases hd : Separates read eff U w
      · exact ⟨w, hl.trans (mono (le w)), hd⟩
      simp only [Separates] at hd; push Not at hd
      obtain ⟨x, hx, y, hy, hr, hv⟩ := hd
      obtain ⟨x, hx, y, hy, hr, v, hv, hne⟩ := near hF (U := U) (φ := after eff w) (fun i hi => mem_after hF w (hU hi)) (inj w)
        (readings read eff w) ⟨x, hx, y, hy, hr, hv⟩
      have lt : a w < a (w ++ v) := (card_image_le_of (F := U) (f := readings read eff (w ++ v)) (g := readings read eff w)
        fun x _ y _ h => (readings_append_inj h).1).2 ⟨x, hx, y, hy, fun h' => hne (readings_append_inj h').2, hr⟩
      refine ih (w ++ v) (by omega) (le_trans ?_ (mono (show a w + 1 ≤ a (w ++ v) from lt)))
      have p := pos w
      obtain ⟨t, ht⟩ : ∃ t, a w = t + 1 := ⟨a w - 1, by omega⟩
      change v.length ≤ a w + _ at hv
      have c2 : (a w + 1).choose 2 = a w + (a w).choose 2 := by rw [Nat.choose_succ_succ' (a w) 1, Nat.choose_one_right]
      rw [List.length_append, c2]
      rw [ht] at hl hv ⊢
      simp only [Nat.add_sub_cancel, Nat.succ_mul] at hl ⊢
      omega
  exact key U.card [] (by omega) (by simp)

/-- **Generation 2.** For operations that can be postponed `(n - m) + C(m,2)` operations settle for good everything that a strategy does. -/
theorem one_list_later [DecidableEq X] (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) :
    ∃ (m : ℕ) (w : List E), (∀ u, m ≤ (F.image (after eff u)).card) ∧ (F.image (after eff w)).card = m ∧
      w.length ≤ (F.card - m) + m.choose 2 ∧
      ∀ I : Set (Set X), Down I → Win (exact read eff) (ForGood eff I) (F : Set X) → ListSettles read eff F (ForGood eff I) w := by
  obtain ⟨w₁, l₁, f₁⟩ := merge_later hF hL
  obtain ⟨w₂, l₂, t₂⟩ := separate_sharp (read := read) (image_closed hF hL w₁) subset_rfl (final_injOn f₁)
  refine ⟨_, w₁ ++ w₂, final_least hF f₁, card_after f₁ w₂, ?_, settles_of_complete hn hF f₁ t₂⟩
  rw [List.length_append]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at l₂
  exact Nat.add_le_add l₁ l₂

/-- For permutations: `C(n,2)` where `one_list_sharper` gives `(n-1)^2`. -/
theorem one_list_perm [DecidableEq X] (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hi : ∀ e, Set.InjOn (eff e) F) :
    ∃ w : List E, w.length ≤ F.card.choose 2 ∧
      ∀ I : Set (Set X), Down I → Win (exact read eff) (ForGood eff I) (F : Set X) → ListSettles read eff F (ForGood eff I) w := by
  obtain ⟨m, w, h1, h2, h3, h4⟩ := one_list_later read eff hn hF (later_of_perm hF hi)
  have hm : m ≤ F.card := (h1 []).trans Finset.card_image_le
  have inj : ∀ u : List E, Set.InjOn (after eff u) F := by
    intro u; induction u with
    | nil => exact fun _ _ _ _ h => h
    | cons e u ih => exact fun a ha b hb k => hi e ha hb (ih (hF e a ha) (hF e b hb) k)
  have : m = F.card := by
    rw [Finset.card_image_of_injOn (inj w)] at h2; exact h2.symm
  subst this
  exact ⟨w, by simpa using h3, h4⟩

/-! ## 3. Brought back: every system -/

/-- What one merging costs when `k` states are left: the pairs passed on the way are not pairs of states left. -/
def room (n m : ℕ) : ℕ := ∑ k ∈ Finset.Ioc m n, (n.choose 2 - k.choose 2 + 1)

theorem choose_two_int (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; push_cast; linarith

theorem room_eq {n : ℕ} (hn : 1 ≤ n) : 3 * room n 1 = (n - 1) * (n ^ 2 + 3 - 2 * n) := by
  have key : ∀ j, 1 ≤ j → j ≤ n → 6 * (∑ k ∈ Finset.Ioc 1 j, ((n.choose 2 : ℤ) - k.choose 2 + 1)) =
      (j - 1) * (6 * n.choose 2 + 6 - (j + 1) * j) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro h
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega), Finset.sum_insert (by simp), mul_add, ih (by omega)]
      have := choose_two_int (j + 1)
      push_cast at this ⊢; linarith
  have h := key n hn le_rfl
  have c := choose_two_int n
  have e : ((room n 1 : ℕ) : ℤ) = ∑ k ∈ Finset.Ioc 1 n, ((n.choose 2 : ℤ) - k.choose 2 + 1) := by
    rw [room, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.cast_add, Nat.cast_sub (Nat.choose_le_choose 2 (Finset.mem_Ioc.1 hk).2)]; simp
  have q : 2 * n ≤ n ^ 2 + 3 := by nlinarith [sq_nonneg ((n : ℤ) - 1)]
  zify [hn, q]; rw [← e] at h
  have : (6 : ℤ) * room n 1 = 2 * ((n - 1) * (n ^ 2 + 3 - 2 * n)) := by rw [h]; linear_combination (3 * ((n : ℤ) - 1)) * c
  linarith

theorem merge_near {F U : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hU : U ⊆ F)
    (h : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ v, after eff v x = after eff v y) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ v : List E, v.length ≤ F.card.choose 2 - U.card.choose 2 + 1 ∧ after eff v x = after eff v y := by
  classical
  have h' : ∃ l, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ v : List E, v.length = l ∧ after eff v x = after eff v y := by
    obtain ⟨x, hx, y, hy, hne, v, hv⟩ := h; exact ⟨_, x, hx, y, hy, hne, v, rfl, hv⟩
  obtain ⟨x, hx, y, hy, hne, v, hl, hv⟩ := Nat.find_spec h'
  have hmin : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ u : List E, after eff u x = after eff u y → v.length ≤ u.length :=
    fun x hx y hy hne u hu => hl ▸ Nat.find_min' h' ⟨x, hx, y, hy, hne, u, rfl, hu⟩
  refine ⟨x, hx, y, hy, hne, v, ?_, hv⟩
  let g : ℕ → Finset X := fun i => {after eff (v.take i) x, after eff (v.take i) y}
  have split : ∀ i z, after eff (v.drop i) (after eff (v.take i) z) = after eff v z := fun i z => by
    rw [← after_append, List.take_append_drop]
  have dist : ∀ i < v.length, after eff (v.take i) x ≠ after eff (v.take i) y := fun i hi he => by
    have := hmin x hx y hy hne _ he; simp at this; omega
  have maps : ∀ i ∈ Finset.Ioo 0 v.length, g i ∈ F.powersetCard 2 \ U.powersetCard 2 := by
    intro i hi
    obtain ⟨h0, h1⟩ := Finset.mem_Ioo.1 hi
    refine Finset.mem_sdiff.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (dist i h1)⟩, fun hm => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact mem_after hF _ (hU hx)
      · rw [Finset.mem_singleton.1 hz]; exact mem_after hF _ (hU hy)
    · have hs := (Finset.mem_powersetCard.1 hm).1
      have := hmin _ (hs (Finset.mem_insert_self _ _)) _ (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (dist i h1)
        (v.drop i) (by rw [split, split, hv])
      simp at this; omega
  have cut : ∀ i j, i < j → j < v.length → g i ≠ g j := by
    intro i j hij hj he
    have hd : after eff (v.drop j) (after eff (v.take i) x) = after eff (v.drop j) (after eff (v.take i) y) := by
      have e1 : after eff (v.take i) x ∈ g j := he ▸ Finset.mem_insert_self _ _
      have e2 : after eff (v.take i) y ∈ g j := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have : ∀ z ∈ g j, after eff (v.drop j) z = after eff v x := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact split j x
        · rw [Finset.mem_singleton.1 hz, split, hv]
      rw [this _ e1, this _ e2]
    have := hmin x hx y hy hne (v.take i ++ v.drop j) (by rw [after_append, after_append, hd])
    simp at this; omega
  have := Finset.card_le_card_of_injOn g maps fun i hi j hj he => by
    have hi := (Finset.mem_Ioo.1 (Finset.mem_coe.1 hi)).2
    have hj := (Finset.mem_Ioo.1 (Finset.mem_coe.1 hj)).2
    rcases lt_trichotomy i j with h | h | h
    exacts [(cut i j h hj he).elim, h, (cut j i h hi he.symm).elim]
  rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono hU), Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Ioo] at this
  omega

theorem room_step {n c d : ℕ} (hd : d < c) (hc : c ≤ n) : room n c + (n.choose 2 - c.choose 2 + 1) ≤ room n d := by
  have e := Finset.sum_insert (s := Finset.Ioc c n) (a := c) (f := fun k => n.choose 2 - k.choose 2 + 1) (by simp)
  rw [room, room, add_comm, ← e]
  refine Finset.sum_le_sum_of_subset fun k hk => ?_
  simp only [Finset.mem_insert, Finset.mem_Ioc] at hk ⊢; omega

theorem merge_sharp [DecidableEq X] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ w : List E, w.length ≤ room F.card (F.image (after eff w)).card ∧ Final eff F w := by
  have key : ∀ k (w : List E), (F.image (after eff w)).card ≤ k → w.length ≤ room F.card (F.image (after eff w)).card →
      ∃ w : List E, w.length ≤ room F.card (F.image (after eff w)).card ∧ Final eff F w := by
    intro k
    induction k with
    | zero => exact fun w hk hl => ⟨w, hl, fun x hx => by
        have := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem (after eff w) hx⟩; omega⟩
    | succ k ih =>
      intro w hk hl
      by_cases hd : Final eff F w
      · exact ⟨w, hl, hd⟩
      simp only [Final] at hd; push Not at hd
      obtain ⟨x, hx, y, hy, hne, u, hu⟩ := hd
      obtain ⟨a, ha, b, hb, hne, v, hv, h⟩ := merge_near (U := F.image (after eff w)) hF
        (Finset.image_subset_iff.2 fun x hx => mem_after hF w hx)
        ⟨_, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy, hne, u, hu⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      have lt : (F.image (after eff (w ++ v))).card < (F.image (after eff w)).card :=
        (card_image_le_of (F := F) (f := after eff w) (g := after eff (w ++ v)) fun a _ b _ e => by rw [after_append, after_append, e]).2
          ⟨x, hx, y, hy, hne, by rw [after_append, after_append, h]⟩
      refine ih (w ++ v) (by omega) (le_trans ?_ (room_step lt Finset.card_image_le))
      rw [List.length_append]; omega
  exact key F.card [] Finset.card_image_le (by simp)

/-- The new length. -/
def cost (n m : ℕ) : ℕ := room n m + ((m - 1) * (n - m) + m.choose 2)

/-- **Generation 3.** The first theorem again, for every system, with the shorter list. -/
theorem one_list_shorter [DecidableEq X] (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ (m : ℕ) (w : List E), (∀ u, m ≤ (F.image (after eff u)).card) ∧ (F.image (after eff w)).card = m ∧
      w.length ≤ cost F.card m ∧
      ∀ I : Set (Set X), Down I → Win (exact read eff) (ForGood eff I) (F : Set X) → ListSettles read eff F (ForGood eff I) w := by
  obtain ⟨w₁, l₁, f₁⟩ := merge_sharp hF
  obtain ⟨w₂, l₂, t₂⟩ := separate_sharp (read := read) hF (U := F.image (after eff w₁))
    (Finset.image_subset_iff.2 fun x hx => mem_after hF w₁ hx) (final_injOn f₁)
  refine ⟨_, w₁ ++ w₂, final_least hF f₁, card_after f₁ w₂, ?_, settles_of_complete hn hF f₁ t₂⟩
  rw [List.length_append]; exact Nat.add_le_add l₁ l₂

theorem choose_two_le {m : ℕ} : m.choose 2 ≤ (m - 1) * (m - 1) := by
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [Nat.choose_two_right, show m + 1 + 1 - 1 = m + 1 from rfl]
    exact Nat.div_le_of_le_mul (by nlinarith)

/-- It is never longer than the old one. -/
theorem cost_le {n m : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : cost n m ≤ (n - m) * n.choose 2 + (m - 1) * (n - 1) := by
  refine Nat.add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ (n.choose 2) fun k hk => ?_).trans (by simp)
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hk
    have := Nat.choose_le_choose 2 h2
    have : 1 ≤ k.choose 2 := Nat.choose_pos (by omega)
    omega
  · have := choose_two_le (m := m)
    have e : (m - 1) * (n - 1) = (m - 1) * (n - m) + (m - 1) * (m - 1) := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-- The bound `(n-1)^2` seen in every search is now proved for every system in which lists lose at most two states. -/
theorem cost_square {n m : ℕ} (hm : 1 ≤ m) (h : m ≤ n) (h2 : n ≤ m + 2) : cost n m ≤ (n - 1) ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have c0 := choose_two_int (t + 1)
  have c1 : (t + 2).choose 2 = (t + 1) + (t + 1).choose 2 := by rw [Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right]
  have c2 : (t + 3).choose 2 = (t + 2) + (t + 2).choose 2 := by rw [Nat.choose_succ_succ' (t + 2) 1, Nat.choose_one_right]
  push_cast at c0
  have r1 : ∀ a, Finset.Ioc a (a + 1) = {a + 1} := fun a => by ext; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  have r2 : ∀ a, Finset.Ioc a (a + 2) = {a + 1, a + 2} := fun a => by
    ext; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  obtain rfl | rfl | rfl : n = t + 1 ∨ n = t + 1 + 1 ∨ n = t + 1 + 2 := by omega
  · simp only [cost, room, Finset.Ioc_self, Finset.sum_empty, Nat.sub_self, Nat.add_sub_cancel]
    zify; nlinarith
  · have e : cost (t + 1 + 1) (t + 1) = 1 + (t * 1 + (t + 1).choose 2) := by
      simp only [cost, room, r1, Finset.sum_singleton, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_add]
    rw [e, Nat.add_sub_cancel]; zify; nlinarith
  · have e : cost (t + 1 + 2) (t + 1) = (t + 2 + 1) + 1 + (t * 2 + (t + 1).choose 2) := by
      simp only [cost, room, r2, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      rw [Finset.sum_pair (by omega)]
      simp only [show t + 1 + 2 = t + 3 from rfl, show t + 1 + 1 = t + 2 from rfl]
      omega
    rw [e, show t + 1 + 2 - 1 = t + 2 from rfl]; zify; nlinarith [sq_nonneg ((t : ℤ) - 1)]

/-- Two sizes: new against old. -/
example : (cost 4 1, (4 - 1) * Nat.choose 4 2 + 0, cost 6 3, (6 - 3) * Nat.choose 6 2 + 2 * 5) = (11, 18, 26, 55) := by decide

/-! ## 4. The set of states need not be finite, only the ways of behaving -/

section Map
variable {Q : Type} {q : X → Q} {read' : E → Q → O} {eff' : E → Q → Q}

theorem q_after (he : ∀ e x, q (eff e x) = eff' e (q x)) (w : List E) (x : X) : q (after eff w x) = after eff' w (q x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact (ih (eff e x)).trans (by rw [he]; rfl)

theorem q_readings (hr : ∀ e x, read e x = read' e (q x)) (he : ∀ e x, q (eff e x) = eff' e (q x)) (w : List E) (x : X) :
    readings read eff w x = readings read' eff' w (q x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simp only [readings]; rw [ih, he, hr]

theorem forGood_map (he : ∀ e x, q (eff e x) = eff' e (q x)) (I : Set (Set Q)) :
    ForGood eff {Γ | q '' Γ ∈ I} = {Γ | q '' Γ ∈ ForGood eff' I} := by
  ext Γ
  refine forall_congr' fun u => ?_
  have : q '' (after eff u '' Γ) = after eff' u '' (q '' Γ) := by
    rw [Set.image_image, Set.image_image]; exact Set.image_congr fun x _ => q_after he u x
  simp only [Set.mem_ofPred_eq, this]

theorem win_map (hr : ∀ e x, read e x = read' e (q x)) (he : ∀ e x, q (eff e x) = eff' e (q x)) {J : Set (Set Q)} {K : Set (Set X)}
    (hK : K = {Γ | q '' Γ ∈ J}) {Γ : Set X} (h : Win (exact read eff) K Γ) : Win (exact read' eff') J (q '' Γ) := by
  subst hK
  induction h with
  | goal h => exact .goal h
  | step U hU _ ih =>
    obtain ⟨e, -, ho, rfl⟩ := hU
    refine .step _ ⟨e, trivial, exact_open _ _ _ _, rfl⟩ ?_
    rintro _ ⟨o, rfl⟩
    have := ih _ ⟨o, rfl⟩
    convert this using 1
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h1, h2⟩
      exact ⟨eff e x, ⟨x, hx, (hr e x).trans h1, rfl⟩, (he e x).trans h2⟩
    · rintro ⟨_, ⟨x, hx, h1, rfl⟩, rfl⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, (hr e x).symm.trans h1, (he e x).symm⟩

/-- The list for the images serves the states themselves, for every question about the images. -/
theorem listSettles_map (hr : ∀ e x, read e x = read' e (q x)) (he : ∀ e x, q (eff e x) = eff' e (q x)) {I : Set (Set Q)}
    (hI : Down I) {F : Set X} {w : List E} (h : ListSettles read' eff' (q '' F) (ForGood eff' I) w) :
    ListSettles read eff F (ForGood eff {Γ | q '' Γ ∈ I}) w := by
  intro o
  rw [forGood_map he]
  refine forGood_down hI ?_ (h o)
  rintro _ ⟨_, ⟨x, hx, h1, rfl⟩, rfl⟩
  exact ⟨q x, ⟨x, hx, rfl⟩, (q_readings hr he w x).symm.trans h1, (q_after he w x).symm⟩
end Map

/-- Two states with the same behaviour are one. -/
def twin (read : E → X → O) (eff : E → X → X) : Setoid X where
  r := Twins read eff
  iseqv := ⟨fun _ _ => rfl, fun h u => (h u).symm, fun h k u => (h u).trans (k u)⟩

/-- **Generation 4.** `F` may be infinite. If its states behave in `k` ways, one list of length `cost k m` settles for good every question
about behaviour that any strategy settles for good; `m` is the least number of ways of behaving that a list leaves. -/
theorem one_list_behaviours (read : E → X → O) (eff : E → X → X) {F : Set X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hfin : (Quotient.mk (twin read eff) '' F).Finite) :
    ∃ (m : ℕ) (w : List E), (∀ u, m ≤ (Quotient.mk (twin read eff) '' (after eff u '' F)).ncard) ∧
      (Quotient.mk (twin read eff) '' (after eff w '' F)).ncard = m ∧
      w.length ≤ cost (Quotient.mk (twin read eff) '' F).ncard m ∧
      ∀ (Y : Type) (R : X → Y → Prop), (∀ x x' y, Twins read eff x x' → R x y → R x' y) →
        (Win (exact read eff) (ForGood eff (answers (reply R))) F ↔ ListSettles read eff F (ForGood eff (answers (reply R))) w) := by
  classical
  let q : X → Quotient (twin read eff) := Quotient.mk _
  let read' : E → Quotient (twin read eff) → O := fun e => Quotient.lift (read e) fun x y h => by simpa [readings] using h [e]
  let eff' : E → Quotient (twin read eff) → Quotient (twin read eff) := fun e => Quotient.map (eff e) fun x y h => Twins.after h [e]
  have hr : ∀ e x, read e x = read' e (q x) := fun _ _ => rfl
  have he : ∀ e x, q (eff e x) = eff' e (q x) := fun _ _ => rfl
  let G : Finset (Quotient (twin read eff)) := hfin.toFinset
  have hG : (G : Set (Quotient (twin read eff))) = q '' F := hfin.coe_toFinset
  have hGc : G.card = (q '' F).ncard := by rw [← hG, Set.ncard_coe_finset]
  have im (u : List E) : (G.image (after eff' u)).card = (q '' (after eff u '' F)).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, hG, Set.image_image, Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ => (q_after he u x).symm)
  obtain ⟨m, w, h1, h2, h3, h4⟩ := one_list_shorter read' eff' (F := G) (by rw [← Finset.coe_nonempty, hG]; exact hn.image _) (by
    intro e z hz
    rw [← Finset.mem_coe, hG] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨eff e x, hF e x hx, rfl⟩)
  rw [hG] at h4
  refine ⟨m, w, fun u => im u ▸ h1 u, im w ▸ h2, hGc ▸ h3, fun Y R hR => ⟨fun h => ?_, win_of_listSettles (forGood_down (answers_down _)) w _⟩⟩
  let R' : Quotient (twin read eff) → Y → Prop := fun z y => Quotient.lift (fun x => R x y)
    (fun a b h => propext ⟨hR a b y h, hR b a y fun u => (h u).symm⟩) z
  have hI : answers (reply R) = {Γ | q '' Γ ∈ answers (reply R')} := by
    ext Γ
    simp only [Set.mem_ofPred_eq, mem_answers_reply, Set.forall_mem_image]; rfl
  rw [hI] at h ⊢
  exact listSettles_map hr he (answers_down _) (h4 _ (answers_down _) (win_map hr he (forGood_map he _) h))

/-! ## 5. Downstream: words that forget the beginning (`CascadeMemory.State.Observation.ForgettingWords`) -/

section Forget
variable {S A : Type}

/-- The class of the state under `f` now and after every further word. -/
def fut (act : A → S → S) (f : S → O) : Setoid S where
  r s s' := ∀ u, f (after act u s) = f (after act u s')
  iseqv := ⟨fun _ _ => rfl, fun h u => (h u).symm, fun h k u => (h u).trans (k u)⟩

def next (act : A → S → S) (f : S → O) (a : A) : Quotient (fut act f) → Quotient (fut act f) :=
  Quotient.map (act a) fun _ _ h u => h (a :: u)

theorem forgets_iff {act : A → S → S} {f : S → O} {w : List A} {s s' : S} :
    after (next act f) w (Quotient.mk _ s) = after (next act f) w (Quotient.mk _ s') ↔
      ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  rw [← q_after (q := Quotient.mk (fut act f)) (eff := act) (fun _ _ => rfl), ← q_after (q := Quotient.mk (fut act f)) (eff := act) (fun _ _ => rfl),
    Quotient.eq]
  exact forall_congr' fun u => by rw [after_append, after_append]

theorem forgetting (act : A → S → S) (f : S → O) [Finite (Quotient (fut act f))] :
    (∃ w : List A, 3 * w.length ≤ (Nat.card (Quotient (fut act f)) - 1) *
        (Nat.card (Quotient (fut act f)) ^ 2 + 3 - 2 * Nat.card (Quotient (fut act f))) ∧
        ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  classical
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain hS | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty S
  · exact ⟨[], by simp, fun s => (hS.false s).elim⟩
  have := Fintype.ofFinite (Quotient (fut act f))
  obtain ⟨w, hl, hw⟩ := merge_sharp (eff := next act f) (F := Finset.univ) fun _ _ _ => Finset.mem_univ _
  have all : ∀ z z', after (next act f) w z = after (next act f) w z' := by
    intro z z'
    by_contra hne
    have h1 : ∀ z, ∃ s, Quotient.mk (fut act f) s = z := Quotient.exists_rep
    obtain ⟨a, ha⟩ := h1 (after (next act f) w z)
    obtain ⟨b, hb⟩ := h1 (after (next act f) w z')
    obtain ⟨v, hv⟩ := h a b
    refine hw z (Finset.mem_univ _) z' (Finset.mem_univ _) hne v ?_
    rw [← ha, ← hb]; exact forgets_iff.2 hv
  have one : (Finset.univ.image (after (next act f) w)).card = 1 :=
    Finset.card_eq_one.2 ⟨after (next act f) w (Quotient.mk _ s₀), by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨a, h⟩ => h ▸ all _ _, fun h => ⟨_, h.symm⟩⟩⟩
  have pos : 1 ≤ Nat.card (Quotient (fut act f)) := by
    have : Nonempty (Quotient (fut act f)) := ⟨Quotient.mk _ s₀⟩
    exact Nat.card_pos
  rw [one, Finset.card_univ, ← Nat.card_eq_fintype_card] at hl
  exact ⟨w, by rw [← room_eq pos]; omega, fun s s' => forgets_iff.1 (all _ _)⟩

theorem classes_le [Finite S] (act : A → S → S) (f : S → O) : Nat.card (Quotient (fut act f)) ≤ Nat.card S :=
  Nat.card_le_card_of_surjective _ Quotient.mk_surjective

/-- `exists_forgetting_class_iff` in its own words, with less than a third of the cube for its fourth power. -/
theorem forgetting_class_corpus [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, 3 * w.length ≤ Nat.card S ^ 3 ∧ ∀ s s' u, f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s) =
        f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s) =
        f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (forgetting act f).2 h
  refine ⟨w, hl.trans ?_, hw⟩
  have := classes_le act f
  refine le_trans ?_ (Nat.pow_le_pow_left this 3)
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient (fut act f))) with h0 | h0
  · rw [h0]; simp
  · obtain ⟨t, ht⟩ : ∃ t, Nat.card (Quotient (fut act f)) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [ht, Nat.add_sub_cancel, show (t + 1) ^ 2 + 3 - 2 * (t + 1) = t ^ 2 + 2 by have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
                                                                                  omega]
    nlinarith [sq_nonneg t]

/-- The corpus theorem itself, word for word, as a consequence. -/
example [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s) =
        f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s) =
        f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (forgetting_class_corpus act f).2 h
  refine ⟨w, ?_, hw⟩
  rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | h0
  · rw [h0] at hl; simp at hl; simp [hl]
  · have := Nat.pow_le_pow_right h0 (show 3 ≤ 4 by decide); omega

/-- `exists_forgetting_word_iff` in its own words: a third of `(n - 1)(n² - 2n + 3)` letters for its `n³`. -/
theorem forgetting_word_corpus [Finite S] (act : A → S → S) :
    (∃ w : List A, 3 * w.length ≤ (Nat.card S - 1) * (Nat.card S ^ 2 + 3 - 2 * Nat.card S) ∧
        ∀ s s', Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s = Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s') ↔
      ∀ s s', ∃ w : List A, Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s = Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s' := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  have e : Nat.card (Quotient (fut act (id : S → S))) = Nat.card S :=
    (Nat.card_congr (Equiv.ofBijective (Quotient.mk (fut act (id : S → S))) ⟨fun a b k => Quotient.exact k [], Quotient.mk_surjective⟩)).symm
  obtain ⟨w, hl, hw⟩ := (forgetting act (id : S → S)).2 fun s s' => (h s s').imp fun w hw u => by
    change after act w s = after act w s' at hw
    rw [after_append, after_append, hw]
  rw [e] at hl
  exact ⟨w, hl, fun s s' => by have := hw s s' []; rw [List.append_nil] at this; exact this⟩

/-- Letters that can be postponed, commuting ones for example: every word in which each letter occurs `k - 1` times forgets the
beginning, if the beginnings can be forgotten two at a time. -/
theorem forgetting_blind [DecidableEq A] (act : A → S → S) (f : S → O) [Finite (Quotient (fut act f))]
    (hL : ∀ a b s, ∃ u, act b (act a s) = act a (after act u s))
    (h : ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s'))
    {w : List A} (hw : ∀ a, Nat.card (Quotient (fut act f)) - 1 ≤ w.count a) (s s' : S) (u : List A) :
    f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  classical
  have := Fintype.ofFinite (Quotient (fut act f))
  have fin : Final (next act f) Finset.univ w := blind (fun _ _ _ => Finset.mem_univ _) (by
    intro a b z _
    obtain ⟨s, rfl⟩ := Quotient.exists_rep z
    obtain ⟨u, hu⟩ := hL a b s
    refine ⟨u, ?_⟩
    rw [← q_after (q := Quotient.mk (fut act f)) (eff := act) (fun _ _ => rfl)]
    exact congrArg (Quotient.mk (fut act f)) hu) (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  refine forgets_iff.1 ?_ u
  by_contra hne
  obtain ⟨a, ha⟩ := Quotient.exists_rep (after (next act f) w (Quotient.mk _ s))
  obtain ⟨b, hb⟩ := Quotient.exists_rep (after (next act f) w (Quotient.mk _ s'))
  obtain ⟨v, hv⟩ := h a b
  refine fin _ (Finset.mem_univ _) _ (Finset.mem_univ _) hne v ?_
  rw [← ha, ← hb]; exact forgets_iff.2 hv
end Forget

/-! ## 6. `C(n,2)` is attained for permutations of four states -/

theorem perm_sharp : ∃ (read : Bool → Fin 4 → Bool) (eff : Bool → Fin 4 → Fin 4), (∀ e, Function.Injective (eff e)) ∧
    Win (exact read eff) (ForGood eff (answers (reply (Eq : Fin 4 → Fin 4 → Prop)))) (Finset.univ : Finset (Fin 4)) ∧
    ∀ w, ListSettles read eff (Finset.univ : Finset (Fin 4)) (ForGood eff (answers (reply (Eq : Fin 4 → Fin 4 → Prop)))) w →
      Nat.choose 4 2 ≤ w.length := by
  let read : Bool → Fin 4 → Bool := fun e x => e && x == 0
  let eff : Bool → Fin 4 → Fin 4 := fun e => if e then ![0, 1, 3, 2] else ![2, 1, 3, 0]
  have hi : ∀ e, Function.Injective (eff e) := by decide
  have inj : ∀ w : List Bool, Function.Injective (after eff w) := by
    intro w; induction w with
    | nil => exact fun _ _ h => h
    | cons e w ih => exact fun a b h => hi e (ih h)
  have short : ∀ n < 6, ∀ v : Fin n → Bool, ∃ x y : Fin 4, x ≠ y ∧ readings read eff (List.ofFn v) x = readings read eff (List.ofFn v) y := by
    decide +kernel
  obtain ⟨w₀, h₀⟩ : ∃ w : List Bool, ∀ x y, readings read eff w x = readings read eff w y → x = y := by
    obtain ⟨v, hv⟩ : ∃ v : Fin 6 → Bool, ∀ x y, readings read eff (List.ofFn v) x = readings read eff (List.ofFn v) y → x = y := by
      decide +kernel
    exact ⟨_, hv⟩
  refine ⟨read, eff, hi, ?_, fun w h => ?_⟩
  · refine win_of_listSettles (forGood_down (answers_down _)) w₀ _ (listSettles_iff.2 fun x _ u => ⟨after eff (w₀ ++ u) x, fun x' _ hr => ?_⟩)
    rw [h₀ _ _ hr]
  · by_contra hl
    obtain ⟨x, y, hne, hr⟩ := short w.length (by simpa [Nat.choose] using hl) w.get
    rw [List.ofFn_get] at hr
    obtain ⟨z, hz⟩ := listSettles_iff.1 h x (Finset.mem_coe.2 (Finset.mem_univ _)) []
    exact hne (inj (w ++ []) ((hz x (Finset.mem_coe.2 (Finset.mem_univ _)) rfl).trans (hz y (Finset.mem_coe.2 (Finset.mem_univ _)) hr.symm).symm))

end G2
#print axioms G2.merge_later
#print axioms G2.blind
#print axioms G2.blind_iff
#print axioms G2.counts_fail
#print axioms G2.later_of_comm
#print axioms G2.later_of_perm
#print axioms G2.near
#print axioms G2.one_list_later
#print axioms G2.one_list_perm
#print axioms G2.perm_sharp
#print axioms G2.room_eq
#print axioms G2.one_list_shorter
#print axioms G2.cost_le
#print axioms G2.cost_square
#print axioms G2.settles_of_complete
#print axioms G2.one_list_behaviours
#print axioms G2.forgetting
#print axioms G2.forgetting_class_corpus
#print axioms G2.forgetting_word_corpus
#print axioms G2.forgetting_blind
