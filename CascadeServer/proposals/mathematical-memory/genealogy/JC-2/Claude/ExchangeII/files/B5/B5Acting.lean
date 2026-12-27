import B5Shared

/-!
# Lists of tests that read a state and change it

`run eff w x` is the state after the tests `w`, `readings` what they show.  `exists_list_cubic`: on a finite family of
`n` states that the tests do not leave, if for every two states some list tells them apart or makes them alike for good,
then one list of at most `(n - 1) * n ^ 2` tests does so for all pairs at once.
-/

namespace B5
variable {X E Y A B : Type*}

abbrev run (eff : E → X → X) (w : List E) (x : X) : X := w.foldl (fun z e => eff e z) x

def readings (read : E → X → Y) (eff : E → X → X) : List E → X → List Y
  | [], _ => []
  | e :: w, x => read e x :: readings read eff w (eff e x)

variable {read : E → X → Y} {eff : E → X → X} {F : Set X} {w v : List E} {x y : X}

theorem run_append : run eff (w ++ v) x = run eff v (run eff w x) := List.foldl_append ..

theorem readings_append : readings read eff (w ++ v) x = readings read eff w x ++ readings read eff v (run eff w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg _ ih

theorem length_readings : (readings read eff w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg _ ih

theorem readings_append_eq_iff : readings read eff (w ++ v) x = readings read eff (w ++ v) y ↔
    readings read eff w x = readings read eff w y ∧
      readings read eff v (run eff w x) = readings read eff v (run eff w y) := by
  rw [readings_append, readings_append]
  exact ⟨fun h => List.append_inj h (by rw [length_readings, length_readings]), fun h => by rw [h.1, h.2]⟩

theorem run_mem (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hx : x ∈ F) : run eff w x ∈ F := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih => exact ih (hcl e x hx)

/-- Different readings show at some first test. -/
theorem exists_read_ne (h : readings read eff w x ≠ readings read eff w y) :
    ∃ u e, read e (run eff u x) ≠ read e (run eff u y) := by
  induction w generalizing x y with
  | nil => exact absurd rfl h
  | cons e w ih =>
    by_cases he : read e x = read e y
    · obtain ⟨u, e', hu⟩ := ih (x := eff e x) (y := eff e y) fun hr => h (by simp [readings, he, hr])
      exact ⟨e :: u, e', hu⟩
    · exact ⟨[], e, he⟩

/-- A set of states that can be reached at all is reached in fewer steps than there are states. -/
theorem exists_run_short (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hx : x ∈ F) {G : X → Prop}
    (h : ∃ w, G (run eff w x)) : ∃ w : List E, w.length < F.ncard ∧ G (run eff w x) := by
  classical
  have h' : ∃ n, ∃ w : List E, w.length = n ∧ G (run eff w x) := h.elim fun w hw => ⟨_, w, rfl, hw⟩
  obtain ⟨w, hw, hG⟩ := Nat.find_spec h'
  refine ⟨w, ?_, hG⟩
  let g (i : Fin (w.length + 1)) : F := ⟨run eff (w.take i) x, run_mem hcl hx⟩
  have key (i j : Fin (w.length + 1)) (hij : i < j) : g i ≠ g j := fun he => by
    have he : run eff (w.take i) x = run eff (w.take j) x := congrArg Subtype.val he
    have := Nat.find_min' h' ⟨w.take i ++ w.drop j, rfl, by rwa [run_append, he, ← run_append, List.take_append_drop]⟩
    simp only [List.length_append, List.length_take, List.length_drop] at this
    have := j.2
    have : (i : ℕ) < j := hij
    omega
  have inj : Function.Injective g := fun i j he => by
    rcases lt_trichotomy i j with h | h | h
    exacts [(key _ _ h he).elim, h, (key _ _ h he.symm).elim]
  have := hF.to_subtype
  have := Nat.card_le_card_of_injective g inj
  rwa [Nat.card_fin, Nat.card_coe_set_eq] at this

/-- The list `w` tells `x` and `y` apart or gives them one value of `g`. -/
def Parted (read : E → X → Y) (eff : E → X → X) (g : X → B) (w : List E) (x y : X) : Prop :=
  readings read eff w x = readings read eff w y → g (run eff w x) = g (run eff w y)

/-- The main step, for a value `g` that is kept by every test and settles every reading. -/
theorem exists_parted_of_stable (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) {g : X → B}
    (hg : ∀ x y, g x = g y → ∀ e, read e x = read e y ∧ g (eff e x) = g (eff e y))
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ w, Parted read eff g w x y) :
    ∃ w : List E, w.length ≤ (F.ncard - 1) * F.ncard ^ 2 ∧ ∀ x ∈ F, ∀ y ∈ F, Parted read eff g w x y := by
  classical
  have keep (v : List E) {x y : X} (hxy : g x = g y) :
      readings read eff v x = readings read eff v y ∧ g (run eff v x) = g (run eff v y) := by
    induction v generalizing x y with
    | nil => exact ⟨rfl, hxy⟩
    | cons e v ih =>
      obtain ⟨h1, h2⟩ := hg _ _ hxy e
      exact ⟨by simp [readings, h1, (ih h2).1], (ih h2).2⟩
  -- a short list for one pair
  have short (x) (hx : x ∈ F) (y) (hy : y ∈ F) : ∃ v : List E, v.length ≤ F.ncard ^ 2 ∧ Parted read eff g v x y := by
    let eff2 (e : E) (p : X × X) : X × X := (eff e p.1, eff e p.2)
    have hrun (w : List E) (p : X × X) : run eff2 w p = (run eff w p.1, run eff w p.2) := by
      induction w generalizing p with
      | nil => rfl
      | cons e w ih => exact ih _
    obtain ⟨v, hv, hG⟩ := exists_run_short (eff := eff2) (x := (x, y)) (hF.prod hF)
      (fun e p hp => ⟨hcl e _ hp.1, hcl e _ hp.2⟩) ⟨hx, hy⟩
      (G := fun p => g p.1 = g p.2 ∨ ∃ e, read e p.1 ≠ read e p.2) (by
        obtain ⟨v, hv⟩ := h x hx y hy
        by_cases hr : readings read eff v x = readings read eff v y
        · exact ⟨v, .inl (by rw [hrun]; exact hv hr)⟩
        · obtain ⟨u, e, hu⟩ := exists_read_ne hr
          exact ⟨u, .inr ⟨e, by rw [hrun]; exact hu⟩⟩)
    rw [Set.ncard_prod, ← pow_two] at hv
    rw [hrun] at hG
    obtain hG | ⟨e, he⟩ := hG
    · exact ⟨v, hv.le, fun _ => hG⟩
    · refine ⟨v ++ [e], by simpa using hv, fun hr => ?_⟩
      exact absurd (List.cons.inj (readings_append_eq_iff.1 hr).2).1 he
  -- what is left: the pairs (readings, value) against the readings alone
  let K (w : List E) : Finset (List Y × B) := hF.toFinset.image fun x => (readings read eff w x, g (run eff w x))
  let R (w : List E) : Finset (List Y) := hF.toFinset.image fun x => readings read eff w x
  have hKR (w) : (R w).card ≤ (K w).card := by
    rw [show R w = (K w).image Prod.fst by simp [R, K, Finset.image_image, Function.comp_def]]
    exact Finset.card_image_le
  have step (w v : List E) : (K (w ++ v)).card ≤ (K w).card ∧ (R w).card ≤ (R (w ++ v)).card ∧
      ∀ x ∈ F, ∀ y ∈ F, ¬ Parted read eff g w x y → Parted read eff g v (run eff w x) (run eff w y) →
        (K (w ++ v)).card < (K w).card ∨ (R w).card < (R (w ++ v)).card := by
    let up (k : List Y × B) : List Y × B :=
      if hk : ∃ x ∈ F, (readings read eff w x, g (run eff w x)) = k then
        (readings read eff (w ++ v) hk.choose, g (run eff (w ++ v) hk.choose)) else k
    have hup (x) (hx : x ∈ F) : up (readings read eff w x, g (run eff w x)) =
        (readings read eff (w ++ v) x, g (run eff (w ++ v) x)) := by
      have hk : ∃ z ∈ F, (readings read eff w z, g (run eff w z)) = (readings read eff w x, g (run eff w x)) :=
        ⟨x, hx, rfl⟩
      have hs := Prod.mk.inj hk.choose_spec.2
      have := keep v hs.2
      simp only [up, dite_eq_left hk]
      exact Prod.ext (readings_append_eq_iff.2 ⟨hs.1, this.1⟩) (by simpa only [run_append] using this.2)
    have hK : K (w ++ v) = (K w).image up := by
      ext k
      simp only [K, Finset.mem_image, Set.Finite.mem_toFinset, exists_exists_and_eq_and]
      exact exists_congr fun x => and_congr_right fun hx => by rw [hup x hx]
    have hR : R w = (R (w ++ v)).image (List.take w.length) := by
      ext r
      simp only [R, Finset.mem_image, Set.Finite.mem_toFinset, exists_exists_and_eq_and]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      rw [readings_append, List.take_left' length_readings]
    refine ⟨hK ▸ Finset.card_image_le, hR ▸ Finset.card_image_le, fun x hx y hy hn hv => ?_⟩
    simp only [Parted, Classical.not_imp] at hn
    have mK (z) (hz : z ∈ F) : (readings read eff w z, g (run eff w z)) ∈ (K w : Set _) := by
      simpa [K] using ⟨z, hz, rfl, rfl⟩
    have mR (z) (hz : z ∈ F) : readings read eff (w ++ v) z ∈ (R (w ++ v) : Set _) := by
      simpa [R] using ⟨z, hz, rfl⟩
    by_cases hr : readings read eff v (run eff w x) = readings read eff v (run eff w y)
    · left
      rw [hK]
      refine lt_of_le_of_ne Finset.card_image_le fun hc => hn.2 ?_
      refine (Prod.mk.inj (Finset.card_image_iff.1 hc (mK x hx) (mK y hy) ?_)).2
      rw [hup x hx, hup y hy]
      exact Prod.ext (readings_append_eq_iff.2 ⟨hn.1, hr⟩) (by simpa only [run_append] using hv hr)
    · right
      conv_lhs => rw [hR]
      refine lt_of_le_of_ne Finset.card_image_le fun hc => hr ?_
      refine (readings_append_eq_iff.1 (Finset.card_image_iff.1 hc (mR x hx) (mR y hy) ?_)).2
      rw [readings_append, readings_append, List.take_left' length_readings, List.take_left' length_readings, hn.1]
  have main (m : ℕ) (w : List E) (hm : (K w).card ≤ (R w).card + m) :
      ∃ v : List E, v.length ≤ m * F.ncard ^ 2 ∧ ∀ x ∈ F, ∀ y ∈ F, Parted read eff g (w ++ v) x y := by
    induction m generalizing w with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      by_contra! hc
      obtain ⟨x, hx, y, hy, hn⟩ := hc
      rw [List.append_nil] at hn
      obtain ⟨v, -, hv⟩ := short _ (run_mem (w := w) hcl hx) _ (run_mem hcl hy)
      have := step w v
      have := this.2.2 x hx y hy hn hv
      have := hKR (w ++ v)
      omega
    | succ m ih =>
      by_cases hc : ∀ x ∈ F, ∀ y ∈ F, Parted read eff g w x y
      · exact ⟨[], by simp, by simpa using hc⟩
      push Not at hc
      obtain ⟨x, hx, y, hy, hn⟩ := hc
      obtain ⟨v, hl, hv⟩ := short _ (run_mem (w := w) hcl hx) _ (run_mem hcl hy)
      have h0 := step w v
      have := h0.2.2 x hx y hy hn hv
      obtain ⟨v', hl', hv'⟩ := ih (w ++ v) (by omega)
      exact ⟨v ++ v', by rw [List.length_append, add_mul, one_mul]; omega, by simpa using hv'⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨[], by simp, by simp⟩
  obtain ⟨w, hl, hw⟩ := main (F.ncard - 1) [] (by
    have h1 : (K []).card ≤ F.ncard := by
      rw [Set.ncard_eq_toFinset_card F hF]; exact Finset.card_image_le
    have h2 : 0 < (R []).card := Finset.card_pos.2 ⟨[], by simpa [R, readings] using ⟨x0, hx0⟩⟩
    omega)
  exact ⟨w, hl, by simpa using hw⟩

/-- **One list for all pairs, within the cube.** -/
theorem exists_list_cubic (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) {f : X → A}
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, readings read eff v x = readings read eff v y →
      ∀ u, f (run eff u (run eff v x)) = f (run eff u (run eff v y))) :
    ∃ w : List E, w.length ≤ (F.ncard - 1) * F.ncard ^ 2 ∧ ∀ x ∈ F, ∀ y ∈ F,
      readings read eff w x = readings read eff w y → ∀ u, f (run eff u (run eff w x)) = f (run eff u (run eff w y)) := by
  obtain ⟨w, hl, hw⟩ := exists_parted_of_stable (read := read) (eff := eff) hF hcl
    (g := fun x (u : List E) => (f (run eff u x), readings read eff u x))
    (fun x y hxy e => ⟨by simpa [readings] using (Prod.mk.inj (congrFun hxy [e])).2, funext fun u => by
      have := Prod.mk.inj (congrFun hxy (e :: u))
      exact Prod.ext this.1 (List.cons.inj this.2).2⟩)
    (fun x hx y hy => by
      obtain ⟨v, hv⟩ := h x hx y hy
      by_cases hr : ∀ u, readings read eff (v ++ u) x = readings read eff (v ++ u) y
      · exact ⟨v, fun h0 => funext fun u => Prod.ext (hv h0 u) (readings_append_eq_iff.1 (hr u)).2⟩
      · push Not at hr
        exact ⟨v ++ hr.choose, fun h0 => absurd h0 hr.choose_spec⟩)
  exact ⟨w, hl, fun x hx y hy hr u => (Prod.mk.inj (congrFun (hw x hx y hy hr) u)).1⟩

end B5
