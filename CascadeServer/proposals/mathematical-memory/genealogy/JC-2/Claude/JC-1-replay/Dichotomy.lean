import Depth
set_option autoImplicit false
open Finset
namespace Exchange
open Classical
variable {M T B W : Type} [Fintype M] [AddCommMonoid W]

theorem run_clear (A : T → M → Prop) (fill : B → M → W) (b : B) (hb : fill b = 0) (s : M → W) (K : List T) (m : M) :
    run A fill s (K.map fun t => (t, b)) m = if ∃ t ∈ K, A t m then 0 else s m := by
  induction K generalizing s with
  | nil => simp [run]
  | cons t K ih =>
    have := ih (act A fill s (t, b))
    simp only [run, List.map_cons, List.foldl_cons] at this ⊢
    rw [this]
    by_cases h1 : ∃ t ∈ K, A t m
    · have h2 : ∃ u ∈ t :: K, A u m := let ⟨u, hu, e⟩ := h1; ⟨u, List.mem_cons_of_mem _ hu, e⟩
      rw [if_pos h1, if_pos h2]
    · by_cases h3 : A t m
      · rw [if_neg h1, if_pos ⟨t, List.mem_cons_self, h3⟩]; simp [act, h3, hb]
      · rw [if_neg h1, if_neg]
        · simp [act, h3]
        · rintro ⟨u, hu, e⟩
          rcases List.mem_cons.1 hu with rfl | hu
          exacts [h3 e, h1 ⟨u, hu, e⟩]

theorem read_clear (A : T → M → Prop) (fill : B → M → W) (b : B) (hb : fill b = 0) (s : M → W) (K : Finset T) :
    read (run A fill s (K.toList.map fun t => (t, b))) = left A s K := by
  simp only [read, run_clear A fill b hb, left, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : ∃ t ∈ K, A t m
  · rw [if_pos (by simpa using h), if_neg (by push Not; exact h)]
  · rw [if_neg (by simpa using h), if_pos (by push Not at h; exact h)]

/-- **Any commutative monoid.** With clearing available and at most `k + 1` profiles, words of length `k` suffice. -/
theorem depth_linear (A : T → M → Prop) (fill : B → M → W) (b : B) (hb : fill b = 0) (s s' : M → W) (k : ℕ)
    (hP : (profiles A).card ≤ k + 1)
    (h : ∀ w : List (T × B), w.length ≤ k → read (run A fill s w) = read (run A fill s' w)) :
    ∀ w : List (T × B), read (run A fill s w) = read (run A fill s' w) := by
  have full : ∀ K : Finset T, left A s K = left A s' K := by
    intro K
    rcases K.eq_empty_or_nonempty with rfl | ⟨t0, _⟩
    · rw [← read_clear A fill b hb, ← read_clear A fill b hb]; exact h _ (by simp)
    have : Nonempty T := ⟨t0⟩
    by_cases he : ∃ m, ∀ t ∈ K, ¬ A t m
    · obtain ⟨m0, h0⟩ := he
      let H := (profiles A).filter fun p => ∃ t ∈ K, p t = true
      have hc : ∀ p ∈ H, ∃ t ∈ K, p t = true := fun p hp => (mem_filter.1 hp).2
      choose! f hf using hc
      let K' := H.image f
      have hsub : K' ⊆ K := image_subset_iff.2 fun p hp => (hf p hp).1
      have hlt : H.card < (profiles A).card := card_lt_card (filter_ssubset.2 ⟨prof A m0, mem_image_of_mem _ (mem_univ _),
        by rintro ⟨t, ht, e⟩; exact h0 t ht (by simpa [prof] using e)⟩)
      have hk : K'.card ≤ k := card_image_le.trans (by omega)
      have e : ∀ r : M → W, left A r K = left A r K' := fun r => by
        simp only [left]; congr 1; ext m; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun g t ht => g t (hsub ht), fun g t ht ha => ?_⟩
        have hp : prof A m ∈ H := mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), t, ht, by simpa [prof] using ha⟩
        exact g _ (mem_image_of_mem f hp) (by simpa [prof] using (hf _ hp).2)
      rw [e, e, ← read_clear A fill b hb, ← read_clear A fill b hb]
      exact h _ (by simpa using hk)
    · have : (univ.filter fun m => ∀ t ∈ K, ¬ A t m) = ∅ := filter_eq_empty_iff.2 fun m _ hm => he ⟨m, hm⟩
      simp [left, this]
  intro w
  obtain ⟨c, hc⟩ := read_run A fill w
  rw [hc, hc, full]

theorem left_single (A : T → M → Prop) (K : Finset T) (m0 : M) (h : ∀ m, (∀ t ∈ K, ¬ A t m) ↔ m = m0) (r : M → W) :
    left A r K = r m0 := by
  have : (univ.filter fun m => ∀ t ∈ K, ¬ A t m) = {m0} := by ext m; rw [mem_filter, mem_singleton]; simp only [mem_univ, true_and, h]
  rw [left, this, sum_singleton]

theorem left_two (A : T → M → Prop) (K : Finset T) (x y : M) (hx : ∀ t ∈ K, ¬ A t x) (hy : ∀ t ∈ K, ¬ A t y) (hxy : y ≠ x)
    (r r' : M → W) (h : ∀ m, m ≠ x → r m = r' m) (e : r x + r y = r' x + r' y) : left A r K = left A r' K := by
  have h0 : x ∈ univ.filter fun m => ∀ t ∈ K, ¬ A t m := mem_filter.2 ⟨mem_univ _, hx⟩
  have h1 : y ∈ (univ.filter fun m => ∀ t ∈ K, ¬ A t m).erase x := mem_erase.2 ⟨hxy, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  have sp : ∀ r : M → W, left A r K = _ := fun r =>
    (add_sum_erase _ r h0).symm.trans (congrArg (r x + ·) (add_sum_erase _ r h1).symm)
  rw [sp r, sp r', ← add_assoc, ← add_assoc, e]
  congr 1
  exact sum_congr rfl fun m hm => h m (mem_erase.1 (mem_erase.1 hm).2).1

theorem left_flip (A : T → M → Prop) (K : Finset T) (σ : M → M) (hσ : ∀ m, σ (σ m) = m)
    (hp : ∀ m, (∀ t ∈ K, ¬ A t m) → ∀ t ∈ K, ¬ A t (σ m)) (r r' : M → W) (h : ∀ m, r m = r' (σ m)) :
    left A r K = left A r' K := by
  rw [left, left]
  exact sum_nbij' σ σ (fun m hm => mem_filter.2 ⟨mem_univ _, hp m (mem_filter.1 hm).2⟩)
    (fun m hm => mem_filter.2 ⟨mem_univ _, hp m (mem_filter.1 hm).2⟩) (fun m _ => hσ m) (fun m _ => hσ m) fun m _ => h m

theorem untouched {n : ℕ} (w : List (Fin n × B)) (h : w.length < n) : ∃ j, ∀ c ∈ w, c.1 ≠ j := by
  by_contra! hc
  have : (univ : Finset (Fin n)) ⊆ (w.map Prod.fst).toFinset := fun j _ => by
    obtain ⟨c, hc, e⟩ := hc j; simp only [List.mem_toFinset, List.mem_map]; exact ⟨c, hc, e⟩
  have := (card_le_card this).trans (List.toFinset_card_le _)
  simp at this; omega

/-- **Sharp when addition does not cancel**: `k + 1` profiles, and only words of length at least `k` tell the states apart. -/
theorem linear_sharp (hW : ¬ IsCancelAdd W) (k : ℕ) : ∃ (A : Fin k → Option (Fin k) → Prop) (s s' : Option (Fin k) → W),
    (profiles A).card = k + 1 ∧
    (∀ (B : Type) (fill : B → Option (Fin k) → W) (w : List (Fin k × B)), w.length < k →
      read (run A fill s w) = read (run A fill s' w)) ∧
    ∃ w : List (Fin k × Unit), w.length = k ∧ read (run A (fun _ => 0) s w) ≠ read (run A (fun _ => 0) s' w) := by
  obtain ⟨c, a, b, hc, hab⟩ : ∃ c a b : W, a + c = b + c ∧ a ≠ b := by
    by_contra! hc
    exact hW { add_left_cancel := fun c a b h => hc c a b (by simpa [add_comm] using h)
               add_right_cancel := fun c a b h => hc c a b h }
  let A : Fin k → Option (Fin k) → Prop := fun t m => m = some t
  refine ⟨A, fun m => m.elim a fun _ => c, fun m => m.elim b fun _ => c, ?_, ?_, univ.toList.map fun t => (t, ()), by simp, ?_⟩
  · suffices hi : Function.Injective (prof A) by
      rw [profiles]; trans (univ : Finset (Option (Fin k))).card
      · convert card_image_of_injective _ hi
      · simp
    intro x y e
    have e' : ∀ t, (x = some t ↔ y = some t) := fun t => by simpa [prof, A] using congrFun e t
    rcases x with _ | x
    · rcases y with _ | y
      · rfl
      · exact (e' y).2 rfl
    · exact ((e' x).1 rfl).symm
  · intro B fill w hw
    obtain ⟨j, hj⟩ := untouched w hw
    obtain ⟨d, hd⟩ := read_run A fill w
    rw [hd, hd]
    congr 1
    refine left_two A _ none (some j) (by simp [A]) ?_ (by simp) _ _ ?_ ?_
    · intro t ht e
      obtain ⟨c, hc, rfl⟩ : ∃ c ∈ w, c.1 = t := by simpa using ht
      exact hj c hc (Option.some.inj e).symm
    · rintro (_ | m) hm
      · exact absurd rfl hm
      · rfl
    · exact hc
  · rw [read_clear A (fun _ : Unit => 0) () rfl, read_clear A (fun _ : Unit => 0) () rfl]
    rw [left_single A _ none fun m => by rcases m with _ | m <;> simp [A]]
    rw [left_single A _ none fun m => by rcases m with _ | m <;> simp [A]]
    exact hab

def parity {k : ℕ} (x : Fin k → Bool) : ZMod 2 := ∑ i, if x i then 1 else 0
theorem parity_flip {k : ℕ} (x : Fin k → Bool) (i : Fin k) : parity (Function.update x i (!x i)) = parity x + 1 := by
  unfold parity
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => if x j then (1 : ZMod 2) else 0) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if Function.update x i (!x i) j then (1 : ZMod 2) else 0) = ∑ j ∈ univ.erase i, if x j then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  have two : ∀ z : ZMod 2, (0 + z = 1 + z + 1) ∧ (1 + z = 0 + z + 1) := by decide
  cases x i
  · simpa using (two _).2
  · simpa using (two _).1

/-- **Sharp in every nontrivial monoid**: `2 ^ k` profiles, and only words of length at least `k` tell the states apart. -/
theorem log_sharp [Nontrivial W] (k : ℕ) : ∃ (A : Fin k → (Fin k → Bool) → Prop) (s s' : (Fin k → Bool) → W),
    (profiles A).card = 2 ^ k ∧
    (∀ (B : Type) (fill : B → (Fin k → Bool) → W) (w : List (Fin k × B)), w.length < k →
      read (run A fill s w) = read (run A fill s' w)) ∧
    ∃ w : List (Fin k × Unit), w.length = k ∧ read (run A (fun _ => 0) s w) ≠ read (run A (fun _ => 0) s' w) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  let A : Fin k → (Fin k → Bool) → Prop := fun t x => x t = true
  refine ⟨A, fun x => if parity x = 0 then v else 0, fun x => if parity x = 0 then 0 else v, ?_, ?_,
    univ.toList.map fun t => (t, ()), by simp, ?_⟩
  · suffices hi : Function.Injective (prof A) by
      rw [profiles]; trans (univ : Finset (Fin k → Bool)).card
      · convert card_image_of_injective _ hi
      · simp
    intro x y e; funext t; simpa [prof, A] using congrFun e t
  · intro B fill w hw
    obtain ⟨j, hj⟩ := untouched w hw
    obtain ⟨d, hd⟩ := read_run A fill w
    rw [hd, hd]
    congr 1
    refine left_flip A _ (fun x => Function.update x j (!x j)) (fun x => by simp) ?_ _ _ ?_
    · intro x hx t ht
      have : t ≠ j := by
        obtain ⟨c, hc, rfl⟩ : ∃ c ∈ w, c.1 = t := by simpa using ht
        exact hj c hc
      simpa [A, Function.update_of_ne this] using hx t ht
    · intro x
      have two : ∀ z : ZMod 2, (z + 1 = 0) ↔ ¬ z = 0 := by decide
      simp only [parity_flip]
      by_cases h : parity x = 0 <;> simp [two, h]
  · rw [read_clear A (fun _ : Unit => 0) () rfl, read_clear A (fun _ : Unit => 0) () rfl]
    rw [left_single A _ (fun _ => false) fun x => by simp [A, funext_iff]]
    rw [left_single A _ (fun _ => false) fun x => by simp [A, funext_iff]]
    simpa [parity] using hv
#print axioms depth_linear
#print axioms linear_sharp
#print axioms log_sharp
end Exchange
