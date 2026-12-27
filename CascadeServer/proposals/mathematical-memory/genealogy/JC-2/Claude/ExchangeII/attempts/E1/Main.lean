import Mathlib

/-! Two statements.  1: words distinguishing two worlds.  2: coarsest sufficient records, static and dynamic. -/

set_option autoImplicit false

namespace E1

universe u v w

section Run
variable {W : Type u} {Act : Type w}

/-- Final world after a finite sequence of total actions (first action first). -/
def run (step : Act → W → W) : List Act → W → W
  | [], x => x
  | a :: s, x => run step s (step a x)

theorem run_append (step : Act → W → W) (s t : List Act) (x : W) :
    run step (s ++ t) x = run step t (run step s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => exact ih _

end Run

/-! ## Statement 1 -/
section Words
variable {W : Type u} {Act : Type w} {Ans : Type v}

/-- Same final answers after every word of length at most `j`. -/
def E (step : Act → W → W) (q : W → Ans) (j : ℕ) : Setoid W where
  r x y := ∀ s : List Act, s.length ≤ j → q (run step s x) = q (run step s y)
  iseqv := ⟨fun _ _ _ => rfl, fun h s hs => (h s hs).symm, fun h h' s hs => (h s hs).trans (h' s hs)⟩

variable (step : Act → W → W) (q : W → Ans)

theorem E_succ_le (j : ℕ) {x y : W} (h : E step q (j+1) x y) : E step q j x y :=
  fun s hs => h s (by omega)

theorem E_stable {j : ℕ} (h : ∀ x y, E step q j x y → E step q (j+1) x y) :
    ∀ x y, E step q (j+1) x y → E step q (j+2) x y := by
  intro x y hxy s hs
  cases s with
  | nil => exact hxy [] (by simp)
  | cons a s =>
    refine h (step a x) (step a y) (fun t ht => hxy (a :: t) (by simpa using ht)) s ?_
    simpa using hs

theorem E_stable_all {j : ℕ} (h : ∀ x y, E step q j x y → E step q (j+1) x y) (m : ℕ) :
    ∀ x y, E step q j x y → E step q (j+m) x y := by
  have hs : ∀ m, ∀ x y, E step q (j+m) x y → E step q (j+m+1) x y := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih => exact E_stable step q ih
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact fun x y hxy => hs m x y (ih x y hxy)

theorem card_growth [Finite W] (j : ℕ) :
    (∀ x y, E step q j x y → E step q (j+1) x y) ∨
      (Set.range q).ncard + j + 1 ≤ Nat.card (Quotient (E step q (j+1))) := by
  have grow (j : ℕ) (hn : ¬ ∀ x y, E step q j x y → E step q (j+1) x y) :
      Nat.card (Quotient (E step q j)) < Nat.card (Quotient (E step q (j+1))) := by
    let f : Quotient (E step q (j+1)) → Quotient (E step q j) :=
      Quotient.map' id fun _ _ h => E_succ_le step q j h
    have hf : f.Surjective := fun x => x.inductionOn' fun a => ⟨Quotient.mk'' a, rfl⟩
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun hc => hn fun x y h => ?_
    have hi := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc.symm⟩
    exact Quotient.exact (hi.1 (Quotient.sound h))
  have h0 : (Set.range q).ncard ≤ Nat.card (Quotient (E step q 0)) := by
    let g : Quotient (E step q 0) → Set.range q :=
      Quotient.lift (fun x => ⟨q x, x, rfl⟩) fun x y h => Subtype.ext (h [] le_rfl)
    have hg : g.Surjective := by rintro ⟨_, x, rfl⟩; exact ⟨Quotient.mk _ x, rfl⟩
    exact Nat.card_le_card_of_surjective g hg
  induction j with
  | zero =>
    by_cases h : ∀ x y, E step q 0 x y → E step q (0+1) x y
    · exact .inl h
    · have := grow 0 h; right; omega
  | succ j ih =>
    rcases ih with ih | ih
    · exact .inl (E_stable step q ih)
    by_cases h : ∀ x y, E step q (j+1) x y → E step q (j+1+1) x y
    · exact .inl h
    · have := grow _ h; right; omega

/-- **Statement 1.**  `n` worlds, `k` distinct answers: a distinguishable pair is distinguished in `≤ n - k` actions. -/
theorem distinguish_bound [Fintype W] {k : ℕ} (hk : (Set.range q).ncard = k) {x y : W}
    (h : ∃ s, q (run step s x) ≠ q (run step s y)) :
    ∃ s, s.length ≤ Fintype.card W - k ∧ q (run step s x) ≠ q (run step s y) := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hs⟩ := h
  have hst : ∀ x y, E step q (Fintype.card W - k) x y → E step q (Fintype.card W - k + 1) x y := by
    rcases card_growth step q (Fintype.card W - k) with h | h
    · exact h
    · have := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := E step q (Fintype.card W - k + 1)))
      rw [Nat.card_eq_fintype_card (α := W)] at this
      omega
  exact hs (E_stable_all step q hst s.length x y hc s (by omega))

/-- The subtraction above is never truncated. -/
theorem answers_le [Fintype W] : (Set.range q).ncard ≤ Fintype.card W := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (fun x => (⟨q x, x, rfl⟩ : Set.range q)) (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)

/-- `k = 1`: nothing is distinguishable, so there the bound `n - 1` is vacuous and not attained. -/
theorem one_answer (hk : (Set.range q).ncard = 1) (x y : W) (s : List Act) :
    q (run step s x) = q (run step s y) := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hk
  have (z : W) : q z = a := by simpa [ha] using Set.mem_range_self (f := q) z
  rw [this, this]

end Words

/-- **Sharpness**, one action, every `2 ≤ k ≤ n`: some pair needs exactly `n - k` actions. -/
theorem distinguish_sharp {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ∃ (step : Unit → Fin n → Fin n) (q : Fin n → Fin k), (Set.range q).ncard = k ∧
      ∃ x y, (∃ s, s.length = n - k ∧ q (run step s x) ≠ q (run step s y)) ∧
        ∀ s, q (run step s x) ≠ q (run step s y) → n - k ≤ s.length := by
  let step : Unit → Fin n → Fin n := fun _ z => ⟨min (z+1) (n-1), by omega⟩
  let q : Fin n → Fin k := fun z => ⟨z - (n-k), by omega⟩
  have hrun (s : List Unit) (z : Fin n) : ((run step s z : Fin n) : ℕ) = min (z + s.length) (n-1) := by
    induction s generalizing z with
    | nil => simp [run]; omega
    | cons a s ih => simp only [run, ih, step, List.length_cons]; omega
  have hq : Function.Surjective q := fun a => ⟨⟨a + (n-k), by omega⟩, by simp [q]⟩
  refine ⟨step, q, ?_, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨List.replicate (n-k) (), by simp, ?_⟩, fun s hs => ?_⟩
  · rw [hq.range_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · simp only [q, ne_eq, Fin.ext_iff, hrun, List.length_replicate]; omega
  · by_contra hlt
    apply hs
    simp only [q, Fin.ext_iff, hrun]; omega

/-! ## Statement 2 -/
section Records
variable {W : Type u} {Ans : Type v}

/-- A group of worlds has a common allowed answer. -/
def Solvable (A : W → Set Ans) (S : Set W) : Prop := ∃ a, ∀ x ∈ S, a ∈ A x

/-- Every nonempty group with the same record has a common allowed answer. -/
def Sufficient (A : W → Set Ans) {R : Type*} (r : W → R) : Prop :=
  ∀ S : Set W, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, r x = r y) → Solvable A S

/-- `r` never separates worlds that `r'` identifies. -/
def Coarser {R R' : Type*} (r : W → R) (r' : W → R') : Prop := ∀ x y, r' x = r' y → r x = r y

/-- Sufficient, and coarser than every sufficient record. -/
def IsCoarsest (A : W → Set Ans) {R : Type u} (r : W → R) : Prop :=
  Sufficient A r ∧ ∀ (R' : Type u) (r' : W → R'), Sufficient A r' → Coarser r r'

/-- Two worlds share an allowed answer. -/
def Compat (A : W → Set Ans) (x y : W) : Prop := (A x ∩ A y).Nonempty

variable {A : W → Set Ans}

theorem Sufficient.compat {R : Type*} {r : W → R} (h : Sufficient A r) {x y : W} (e : r x = r y) : Compat A x y := by
  obtain ⟨a, ha⟩ := h {x, y} ⟨x, by simp⟩ (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [e])
  exact ⟨a, ha x (by simp), ha y (by simp)⟩

theorem sufficient_of_fibres {R : Type*} {r : W → R} (h : ∀ x, ∃ a, ∀ y, r x = r y → a ∈ A y) : Sufficient A r := by
  rintro S ⟨x, hx⟩ hS
  obtain ⟨a, ha⟩ := h x
  exact ⟨a, fun y hy => ha y (hS x hx y hy)⟩

/-- Merging just one solvable group gives a sufficient record. -/
theorem merge_sufficient (hA : ∀ x, (A x).Nonempty) {S : Set W} (hS : Solvable A S) :
    Sufficient A (fun x => {y | x = y ∨ x ∈ S ∧ y ∈ S}) := by
  refine sufficient_of_fibres fun x => ?_
  by_cases hx : x ∈ S
  · obtain ⟨a, ha⟩ := hS
    refine ⟨a, fun y e => ?_⟩
    have : y ∈ {z | x = z ∨ x ∈ S ∧ z ∈ S} := by rw [e]; exact .inl rfl
    rcases this with rfl | h
    exacts [ha _ hx, ha _ h.2]
  · obtain ⟨a, ha⟩ := hA x
    refine ⟨a, fun y e => ?_⟩
    have : y ∈ {z | x = z ∨ x ∈ S ∧ z ∈ S} := by rw [e]; exact .inl rfl
    rcases this with rfl | h
    exacts [ha, absurd h.1 hx]

theorem IsCoarsest.merges (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsCoarsest A r)
    {S : Set W} (hS : Solvable A S) {x y : W} (hx : x ∈ S) (hy : y ∈ S) : r x = r y := by
  refine h.2 _ _ (merge_sufficient hA hS) x y (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro (rfl | h); exacts [.inr ⟨hy, hx⟩, .inr ⟨hy, h.2⟩]
  · rintro (rfl | h); exacts [.inr ⟨hx, hy⟩, .inr ⟨hx, h.2⟩]

/-- The coarsest record, when there is one, identifies exactly the worlds that share an allowed answer. -/
theorem IsCoarsest.eq_iff (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsCoarsest A r) (x y : W) :
    r x = r y ↔ Compat A x y :=
  ⟨h.1.compat, fun ⟨a, hx, hy⟩ => h.merges hA (S := {x, y}) ⟨a, by rintro _ (rfl | rfl) <;> assumption⟩
    (by simp) (by simp)⟩

/-- **Statement 2, any number of worlds.**  A coarsest sufficient record exists iff each world has an answer allowed at
every world that shares some allowed answer with it. -/
theorem exists_coarsest_iff (hA : ∀ x, (A x).Nonempty) :
    (∃ (R : Type u) (r : W → R), IsCoarsest A r) ↔ ∀ x, ∃ a, ∀ y, Compat A x y → a ∈ A y := by
  constructor
  · rintro ⟨R, r, h⟩ x
    obtain ⟨a, ha⟩ := h.1 {y | r x = r y} ⟨x, rfl⟩ fun y hy z hz => Eq.trans (Eq.symm hy) hz
    exact ⟨a, fun y hy => ha y ((h.eq_iff hA x y).2 hy)⟩
  · intro h
    have tr {x y z : W} (h1 : Compat A x y) (h2 : Compat A y z) : Compat A x z := by
      obtain ⟨a, ha⟩ := h y
      exact ⟨a, ha x (by rwa [Compat, Set.inter_comm]), ha z h2⟩
    refine ⟨Set W, fun x => {y | Compat A x y}, sufficient_of_fibres fun x => ?_, fun R' r' h' x y e => ?_⟩
    · obtain ⟨a, ha⟩ := h x
      refine ⟨a, fun y e => ha y ?_⟩
      have : y ∈ {z | Compat A y z} := by simpa [Compat] using hA y
      rwa [← e] at this
    · have c := h'.compat e
      exact Set.ext fun z => ⟨tr (by rwa [Compat, Set.inter_comm]), tr c⟩

/-- The comparison in `IsCoarsest` covers records with values in any universe. -/
theorem IsCoarsest.coarser (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsCoarsest A r)
    {R' : Type*} {r' : W → R'} (h' : Sufficient A r') : Coarser r r' :=
  fun x y e => (h.eq_iff hA x y).2 (h'.compat e)

/-- Overlapping solvable groups have a solvable union. -/
def UnionClosed (A : W → Set Ans) : Prop :=
  ∀ S T, Solvable A S → Solvable A T → (S ∩ T).Nonempty → Solvable A (S ∪ T)

theorem unionClosed_of_exists (hA : ∀ x, (A x).Nonempty)
    (h : ∃ (R : Type u) (r : W → R), IsCoarsest A r) : UnionClosed A := by
  rintro S T ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hS, hT⟩
  obtain ⟨c, hc⟩ := (exists_coarsest_iff hA).1 h x
  exact ⟨c, by rintro y (hy | hy); exacts [hc y ⟨a, ha x hS, ha y hy⟩, hc y ⟨b, hb x hT, hb y hy⟩]⟩

/-- Over finitely many worlds: iff overlapping solvable groups always have a solvable union. -/
theorem exists_coarsest_iff_unionClosed [Finite W] (hA : ∀ x, (A x).Nonempty) :
    (∃ (R : Type u) (r : W → R), IsCoarsest A r) ↔ UnionClosed A := by
  refine ⟨unionClosed_of_exists hA, fun h => (exists_coarsest_iff hA).2 fun x => ?_⟩
  have key : Solvable A (insert x {y | Compat A x y}) := by
    refine Set.Finite.induction_on_subset (motive := fun F _ => Solvable A (insert x F)) _
      (Set.toFinite {y | Compat A x y}) ?_ ?_
    · obtain ⟨a, ha⟩ := hA x; exact ⟨a, by simpa using ha⟩
    · intro y F hy _ _ ih
      obtain ⟨a, h1, h2⟩ := hy
      have := h _ {x, y} ih ⟨a, by rintro _ (rfl | rfl) <;> assumption⟩ ⟨x, by simp, by simp⟩
      obtain ⟨b, hb⟩ := this
      exact ⟨b, fun z hz => hb z (by simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hz ⊢; tauto)⟩
  obtain ⟨a, ha⟩ := key
  exact ⟨a, fun y hy => ha y (.inr hy)⟩

end Records

/-- Finiteness is needed for the union form: `A n = {m | n ≤ m}`. -/
theorem union_form_fails_infinite :
    let A : ℕ → Set ℕ := fun n => {m | n ≤ m}
    (∀ n, (A n).Nonempty) ∧ UnionClosed A ∧ (∀ x y, Compat A x y) ∧
      ¬ ∃ (R : Type) (r : ℕ → R), IsCoarsest A r := by
  intro A
  have hA (n) : (A n).Nonempty := ⟨n, le_refl n⟩
  have hc (x y) : Compat A x y := ⟨max x y, le_max_left x y, le_max_right x y⟩
  refine ⟨hA, ?_, hc, fun h => ?_⟩
  · rintro S T ⟨a, ha⟩ ⟨b, hb⟩ -
    exact ⟨max a b, by rintro x (hx | hx); exacts [(ha x hx).trans (le_max_left a b), (hb x hx).trans (le_max_right a b)]⟩
  · obtain ⟨a, ha⟩ := (exists_coarsest_iff hA).1 h 0
    exact absurd (ha (a+1) (hc _ _)) (by simp [A])

/-- No test on smaller groups suffices: for `n ≥ 3` worlds every proper group can be solvable (so sharing an answer is
transitive) with no coarsest record. -/
theorem no_smaller_test {n : ℕ} (hn : 3 ≤ n) :
    let A : Fin n → Set (Fin n) := fun i => {i}ᶜ
    (∀ i, (A i).Nonempty) ∧ (∀ S, S ≠ Set.univ → Solvable A S) ∧
      ¬ ∃ (R : Type) (r : Fin n → R), IsCoarsest A r := by
  intro A
  have hp (S : Set (Fin n)) (hS : S ≠ Set.univ) : Solvable A S := by
    obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
    exact ⟨a, fun x hx e => ha (by rwa [show a = x from e])⟩
  have hc (x y) : Compat A x y := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ({x, y} : Finset (Fin n)) := by
      by_contra h
      push Not at h
      have := (Finset.card_le_card (fun a _ => h a : Finset.univ ⊆ ({x, y} : Finset (Fin n)))).trans Finset.card_le_two
      simp at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  have hA (i) : (A i).Nonempty := (hc i i).mono Set.inter_subset_left
  refine ⟨hA, hp, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (exists_coarsest_iff hA).1 h ⟨0, by omega⟩
  exact ha a (hc _ _) rfl

/-! ### After every common sequence of actions -/
section Dynamic
variable {W : Type u} {Ans : Type v} {Act : Type w}

/-- Sufficient after every common finite sequence; the answer may depend on the sequence. -/
def DynSufficient (step : Act → W → W) (A : W → Set Ans) {R : Type*} (r : W → R) : Prop :=
  ∀ s : List Act, Sufficient (fun x => A (run step s x)) r

def IsDynCoarsest (step : Act → W → W) (A : W → Set Ans) {R : Type u} (r : W → R) : Prop :=
  DynSufficient step A r ∧ ∀ (R' : Type u) (r' : W → R'), DynSufficient step A r' → Coarser r r'

/-- Two worlds share an allowed answer after every sequence (possibly a different one each time). -/
def DynCompat (step : Act → W → W) (A : W → Set Ans) (x y : W) : Prop :=
  ∀ s : List Act, Compat A (run step s x) (run step s y)

/-- Plans: an answer for each sequence. -/
def Plans (step : Act → W → W) (A : W → Set Ans) (x : W) : Set (List Act → Ans) :=
  {f | ∀ s, f s ∈ A (run step s x)}

variable {step : Act → W → W} {A : W → Set Ans}

/-- The dynamic problem is the static one with plans as answers. -/
theorem dynSufficient_iff {R : Type*} {r : W → R} : DynSufficient step A r ↔ Sufficient (Plans step A) r := by
  constructor
  · intro h S hS hr
    choose f hf using fun s => h s S hS hr
    exact ⟨f, fun x hx s => hf s x hx⟩
  · intro h s S hS hr
    obtain ⟨f, hf⟩ := h S hS hr
    exact ⟨f s, fun x hx => hf x hx s⟩

theorem isDynCoarsest_iff {R : Type u} {r : W → R} : IsDynCoarsest step A r ↔ IsCoarsest (Plans step A) r := by
  simp only [IsDynCoarsest, IsCoarsest, dynSufficient_iff]

theorem compat_plans {x y : W} : Compat (Plans step A) x y ↔ DynCompat step A x y := by
  constructor
  · rintro ⟨f, h1, h2⟩ s; exact ⟨f s, h1 s, h2 s⟩
  · intro h; choose f hf using h; exact ⟨f, fun s => (hf s).1, fun s => (hf s).2⟩

theorem plans_nonempty (hA : ∀ x, (A x).Nonempty) (x : W) : (Plans step A x).Nonempty := by
  choose f hf using hA; exact ⟨fun s => f (run step s x), fun s => hf _⟩

/-- **Statement 2, dynamic, any number of worlds and actions.** -/
theorem exists_dynCoarsest_iff (hA : ∀ x, (A x).Nonempty) :
    (∃ (R : Type u) (r : W → R), IsDynCoarsest step A r) ↔
      ∀ x s, ∃ a, ∀ y, DynCompat step A x y → a ∈ A (run step s y) := by
  simp only [isDynCoarsest_iff, exists_coarsest_iff (plans_nonempty hA), compat_plans]
  refine forall_congr' fun x => ⟨fun ⟨f, hf⟩ s => ⟨f s, fun y hy => hf y hy s⟩, fun h => ?_⟩
  choose f hf using h
  exact ⟨f, fun y hy s => hf s y hy⟩

theorem IsDynCoarsest.eq_iff (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsDynCoarsest step A r)
    (x y : W) : r x = r y ↔ DynCompat step A x y :=
  ((isDynCoarsest_iff.1 h).eq_iff (plans_nonempty hA) x y).trans compat_plans

/-- A coarsest dynamic record updates itself, though it was only asked for at the start. -/
theorem IsDynCoarsest.congruence (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsDynCoarsest step A r)
    {x y : W} (e : r x = r y) (b : Act) : r (step b x) = r (step b y) :=
  (h.eq_iff hA _ _).2 fun s => (h.eq_iff hA x y).1 e (b :: s)

/-- The static condition implies the dynamic one, whatever the actions. -/
theorem dyn_of_static (hA : ∀ x, (A x).Nonempty) (h : ∃ (R : Type u) (r : W → R), IsCoarsest A r) :
    ∃ (R : Type u) (r : W → R), IsDynCoarsest step A r := by
  refine (exists_dynCoarsest_iff hA).2 fun x s => ?_
  obtain ⟨a, ha⟩ := (exists_coarsest_iff hA).1 h (run step s x)
  exact ⟨a, fun y hy => ha _ (hy s)⟩

/-- If a coarsest static record exists and takes `k` values on `n` worlds, words of length `≤ n - k` decide the
dynamic relation. -/
theorem dynCompat_of_short [Fintype W] (hA : ∀ x, (A x).Nonempty) {R : Type u} {r : W → R} (h : IsCoarsest A r)
    {x y : W} (hs : ∀ s : List Act, s.length ≤ Fintype.card W - (Set.range r).ncard →
      Compat A (run step s x) (run step s y)) : DynCompat step A x y := by
  by_contra hc
  simp only [DynCompat, not_forall, ← h.eq_iff hA] at hc hs
  obtain ⟨s, hl, hne⟩ := distinguish_bound step r rfl hc
  exact hne (hs s hl)

/-- With set-valued answers in general, words of length `≤ n.choose 2 - 1` decide it. -/
theorem dynCompat_of_choose [Fintype W] (hA : ∀ x, (A x).Nonempty) {x y : W}
    (hs : ∀ s : List Act, s.length ≤ (Fintype.card W).choose 2 - 1 →
      Compat A (run step s x) (run step s y)) : DynCompat step A x y := by
  classical
  by_contra hc
  simp only [DynCompat, not_forall] at hc
  have hex : ∃ l, ∃ s : List Act, s.length = l ∧ ¬ Compat A (run step s x) (run step s y) :=
    hc.elim fun s h => ⟨_, s, rfl, h⟩
  obtain ⟨s, hl, hbad⟩ := Nat.find_spec hex
  have hmin : ∀ t : List Act, ¬ Compat A (run step t x) (run step t y) → s.length ≤ t.length := fun t ht =>
    hl ▸ Nat.find_min' hex ⟨t, rfl, ht⟩
  have split (i : ℕ) (z : W) : run step s z = run step (s.drop i) (run step (s.take i) z) := by
    rw [← run_append, List.take_append_drop]
  let p : Fin (s.length + 1) → {e : Sym2 W // ¬ e.IsDiag} := fun i =>
    ⟨s(run step (s.take i) x, run step (s.take i) y), fun hd => by
      rw [Sym2.mk_isDiag_iff] at hd
      apply hbad
      rw [split i x, split i y, hd]
      simpa [Compat] using hA _⟩
  have hp : p.Injective := by
    have key : ∀ i j : Fin (s.length + 1), i < j → p i ≠ p j := by
      intro i j hij e
      have hlt : (s.take i ++ s.drop j).length < s.length := by simp; omega
      refine absurd (hmin (s.take i ++ s.drop j) ?_) (by omega)
      have e' := congrArg Subtype.val e
      simp only [p, Sym2.eq_iff] at e'
      rw [run_append, run_append]
      rcases e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2, ← split, ← split]
      · rw [h1, h2, ← split, ← split, Compat, Set.inter_comm]; exact hbad
    intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key i j h e, key j i h e.symm]
  have := Fintype.card_le_of_injective p hp
  rw [Fintype.card_fin, Sym2.card_subtype_not_diag] at this
  exact hbad (hs s (by omega))

/-- Finitely many worlds, any actions: the union form, for groups solvable after every sequence. -/
theorem exists_dynCoarsest_iff_union [Finite W] (hA : ∀ x, (A x).Nonempty) :
    (∃ (R : Type u) (r : W → R), IsDynCoarsest step A r) ↔
      ∀ S T : Set W, (∀ s, Solvable (fun x => A (run step s x)) S) → (∀ s, Solvable (fun x => A (run step s x)) T) →
        (S ∩ T).Nonempty → ∀ s, Solvable (fun x => A (run step s x)) (S ∪ T) := by
  have e (S : Set W) : Solvable (Plans step A) S ↔ ∀ s, Solvable (fun x => A (run step s x)) S := by
    constructor
    · rintro ⟨f, hf⟩ s; exact ⟨f s, fun x hx => hf x hx s⟩
    · intro h; choose f hf using h; exact ⟨f, fun x hx s => hf s x hx⟩
  simp only [isDynCoarsest_iff, exists_coarsest_iff_unionClosed (plans_nonempty hA), UnionClosed, e]

end Dynamic

/-- The converse of `dyn_of_static` fails: allowed answers `{0}, {0,1}, {1}`, one action swapping the last two worlds.
The coarsest dynamic record there has the two classes `{0}`, `{1, 2}`. -/
theorem dyn_not_static :
    let A : Fin 3 → Set (Fin 2) := ![{0}, {0, 1}, {1}]
    let step : Unit → Fin 3 → Fin 3 := fun _ => ![0, 2, 1]
    (∀ x, (A x).Nonempty) ∧ (∃ (R : Type) (r : Fin 3 → R), IsDynCoarsest step A r) ∧
      ¬ ∃ (R : Type) (r : Fin 3 → R), IsCoarsest A r := by
  intro A step
  have hA : ∀ x, (A x).Nonempty := by
    intro x; fin_cases x <;> simp [A]
  have h0 (s : List Unit) : run step s 0 = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  have h1 (s : List Unit) : ∀ y, y ≠ 0 → run step s y ≠ 0 := by
    induction s with
    | nil => exact fun _ h => h
    | cons a s ih => exact fun y hy => ih _ (by revert y; decide)
  have m1 : ∀ y : Fin 3, y ≠ 0 → (1 : Fin 2) ∈ A y := by
    intro y; fin_cases y <;> simp [A]
  have n02 : ¬ Compat A 0 2 := by simp [Compat, A]
  have sep : ∀ y, DynCompat step A 0 y → y = 0 := by
    intro y hy
    fin_cases y
    · rfl
    · exact absurd (hy [()]) n02
    · exact absurd (hy []) n02
  refine ⟨hA, (exists_dynCoarsest_iff hA).2 fun x s => ?_, fun h => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      refine ⟨0, fun y hy => ?_⟩
      rw [sep y hy, h0]; simp [A]
    · refine ⟨1, fun y hy => m1 _ (h1 s y ?_)⟩
      rintro rfl
      exact hx (sep x fun t => by rw [Compat, Set.inter_comm]; exact hy t)
  · obtain ⟨a, ha⟩ := (exists_coarsest_iff hA).1 h 1
    have a0 := ha 0 (by simp [Compat, A])
    have a2 := ha 2 (by simp [Compat, A])
    simp [A] at a0 a2
    omega

/-! ### The bound `n.choose 2 - 1` is attained -/
namespace Slow

/-- Place of the pair `x < y` in the lexicographic order of the pairs of `Fin n`. -/
def S (n i : ℕ) : ℕ := n.choose 2 - (n - i).choose 2

theorem S_succ {n i : ℕ} (h : i < n) : S n (i+1) = S n i + (n-1-i) := by
  have e : n - i = (n - (i+1)) + 1 := by omega
  have h1 : (n-i).choose 2 = (n-(i+1)) + (n-(i+1)).choose 2 := by
    rw [e, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
  have h2 : (n-i).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  unfold S; omega

theorem S_mono {n i j : ℕ} (h : i ≤ j) : S n i ≤ S n j := by
  have : (n-j).choose 2 ≤ (n-i).choose 2 := Nat.choose_le_choose 2 (by omega)
  unfold S; omega

def pos (n x y : ℕ) : ℕ := S n x + (y - x - 1)

theorem pos_le {n x y x' y' : ℕ} (hy : y < n) (hxy : x < y) (hxy' : x' < y') (hy' : y' < n)
    (h : x' < x ∨ x' = x ∧ y' ≤ y + 1 ∨ y = n-1 ∧ x' = x+1 ∧ y' = x+2) : pos n x' y' ≤ pos n x y + 1 := by
  unfold pos
  rcases h with h | ⟨rfl, h⟩ | ⟨h1, rfl, rfl⟩
  · have := S_mono (n := n) (show x'+1 ≤ x by omega)
    have := S_succ (n := n) (i := x') (by omega)
    omega
  · omega
  · have := S_succ (n := n) (i := x) (by omega)
    omega

/-- The action that moves the pair `i < j` to the next one. -/
def act (n i j z : ℕ) : ℕ :=
  if i < j ∧ j < n then
    if j + 1 < n then (if z ≤ i then z else if z = j then j+1 else i)
    else if i + 2 < n then (if z < i then z else if z = n-1 then i+2 else i+1) else z
  else z

theorem act_lt {n i j z : ℕ} (hz : z < n) : act n i j z < n := by
  unfold act; split_ifs <;> omega

/-- Position, for an unordered pair. -/
def upos (n x y : ℕ) : ℕ := if x < y then pos n x y else pos n y x

theorem upos_act {n i j x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x < y) (hne : act n i j x ≠ act n i j y) :
    upos n (act n i j x) (act n i j y) ≤ pos n x y + 1 := by
  have h1 := act_lt (i := i) (j := j) hx
  have h2 := act_lt (i := i) (j := j) hy
  unfold upos
  split_ifs with h
  · refine pos_le hy hxy h h2 ?_
    clear h1 h2 hne; revert h; unfold act; split_ifs <;> omega
  · refine pos_le hy hxy (by omega) h1 ?_
    clear h1 h2; revert h hne; unfold act; split_ifs <;> omega

theorem upos_comm {n x y : ℕ} (h : x ≠ y) : upos n x y = upos n y x := by
  unfold upos; split_ifs <;> first | rfl | omega

theorem upos_act' {n i j x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hne : act n i j x ≠ act n i j y) :
    upos n (act n i j x) (act n i j y) ≤ upos n x y + 1 := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (upos_act hx hy h hne).trans (by simp [upos, h])
  · rw [upos_comm hne, upos_comm hxy]
    exact (upos_act hy hx h hne.symm).trans (by simp [upos, h])

end Slow

open Slow in
/-- For every `n ≥ 2` some pair of worlds first loses its last common answer after exactly `n.choose 2 - 1` actions,
with only two answers, `{0}`, `{1}` and `{0, 1}` being the allowed sets. -/
theorem choose_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Act : Type) (step : Act → Fin n → Fin n) (A : Fin n → Set Bool), (∀ x, (A x).Nonempty) ∧
      ∃ x y, (∃ s, s.length = n.choose 2 - 1 ∧ ¬ Compat A (run step s x) (run step s y)) ∧
        ∀ s, ¬ Compat A (run step s x) (run step s y) → n.choose 2 - 1 ≤ s.length := by
  let step : ℕ × ℕ → Fin n → Fin n := fun p z => ⟨act n p.1 p.2 z, act_lt z.2⟩
  let A : Fin n → Set Bool := fun z => {b | ((z : ℕ) = n-2 → b = false) ∧ ((z : ℕ) = n-1 → b = true)}
  have hA (x) : (A x).Nonempty := by
    by_cases h : (x : ℕ) = n-1
    · exact ⟨true, fun h' => by omega, fun _ => rfl⟩
    · exact ⟨false, fun _ => rfl, fun h' => absurd h' h⟩
  have last : pos n (n-2) (n-1) = n.choose 2 - 1 := by
    simp only [pos, S, show n - (n-2) = 2 by omega, Nat.choose_self]; omega
  -- an incompatible pair is the last one
  have bad (x y : Fin n) (h : ¬ Compat A x y) : x ≠ y ∧ upos n x y = n.choose 2 - 1 := by
    have h' : ((x : ℕ) = n-2 ∧ (y : ℕ) = n-1) ∨ ((x : ℕ) = n-1 ∧ (y : ℕ) = n-2) := by
      by_contra hc
      apply h
      by_cases h1 : (x : ℕ) = n-1 ∨ (y : ℕ) = n-1
      · exact ⟨true, ⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
      · exact ⟨false, ⟨fun _ => rfl, fun _ => by omega⟩, ⟨fun _ => rfl, fun _ => by omega⟩⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fun e => by rw [e] at h1; omega, ?_⟩
      rw [h1, h2, upos, ite_eq_left (by omega), last]
    · refine ⟨fun e => by rw [e] at h1; omega, ?_⟩
      rw [h1, h2, upos, ite_eq_right (by omega), last]
  have lower (s : List (ℕ × ℕ)) : ∀ x y : Fin n, x ≠ y → ¬ Compat A (run step s x) (run step s y) →
      n.choose 2 - 1 ≤ upos n x y + s.length := by
    induction s with
    | nil => intro x y _ h; exact (bad x y h).2.ge
    | cons a s ih =>
      intro x y hne h
      have hne' : step a x ≠ step a y := by
        intro e
        apply h
        show Compat A (run step s (step a x)) (run step s (step a y))
        rw [e]; simpa [Compat] using hA _
      have h1 := ih _ _ hne' h
      have h2 := upos_act' (i := a.1) (j := a.2) x.2 y.2 (fun e => hne (Fin.ext e)) (fun e => hne' (Fin.ext e))
      simp only [step, List.length_cons] at h1 h2 ⊢
      omega
  -- the walk through all pairs
  have upper (m : ℕ) : ∀ x y : Fin n, x < y → pos n x y + m = n.choose 2 - 1 →
      ∃ s, s.length = m ∧ ¬ Compat A (run step s x) (run step s y) := by
    induction m with
    | zero =>
      intro x y hxy hp
      refine ⟨[], rfl, ?_⟩
      have hxy' : (x : ℕ) < y := hxy
      have hS1 := S_succ (n := n) (i := x) (by omega)
      have hS2 := S_mono (n := n) (show (x : ℕ) ≤ n-2 by omega)
      have hS3 : x + 1 ≤ n - 2 → S n (x+1) ≤ S n (n-2) := fun h => S_mono h
      have : (x : ℕ) = n-2 := by
        by_contra hc
        have := hS3 (by omega)
        rw [← last] at hp
        unfold pos at hp
        omega
      have hy : (y : ℕ) = n-1 := by omega
      rintro ⟨b, h1, h2⟩
      simpa [h1.1 this] using h2.2 hy
    | succ m ih =>
      intro x y hxy hp
      have hxy' : (x : ℕ) < y := hxy
      by_cases h1 : (y : ℕ) + 1 < n
      · have ex : ((step (x, y) x : Fin n) : ℕ) = x := by simp [step, act, hxy', h1]
        have ey : ((step (x, y) y : Fin n) : ℕ) = y + 1 := by
          simp only [step, act]; split_ifs <;> omega
        obtain ⟨s, hs, hb⟩ := ih (step (x, y) x) (step (x, y) y) (by rw [Fin.lt_def]; omega)
          (by rw [ex, ey]; unfold pos at hp ⊢; omega)
        exact ⟨(↑x, ↑y) :: s, by simp [hs], hb⟩
      · have h2 : (x : ℕ) + 2 < n := by
          by_contra hc
          have e1 : (x : ℕ) = n-2 := by omega
          have e2 : (y : ℕ) = n-1 := by omega
          rw [e1, e2, last] at hp; omega
        have ex : ((step (x, y) x : Fin n) : ℕ) = x + 1 := by
          simp only [step, act]; split_ifs <;> omega
        have ey : ((step (x, y) y : Fin n) : ℕ) = x + 2 := by
          simp only [step, act]; split_ifs <;> omega
        have hS := S_succ (n := n) (i := x) (by omega)
        obtain ⟨s, hs, hb⟩ := ih (step (x, y) x) (step (x, y) y) (by rw [Fin.lt_def]; omega)
          (by rw [ex, ey]; unfold pos at hp ⊢; omega)
        exact ⟨(↑x, ↑y) :: s, by simp [hs], hb⟩
  have p0 : pos n 0 1 = 0 := by simp [pos, S]
  refine ⟨ℕ × ℕ, step, A, hA, ⟨0, by omega⟩, ⟨1, by omega⟩, upper _ _ _ (by simp [Fin.lt_def]) (by simp [p0]), ?_⟩
  intro s hs
  have := lower s _ _ (by simp [Fin.ext_iff]) hs
  simpa [upos, p0] using this

end E1

#print axioms E1.distinguish_bound
#print axioms E1.answers_le
#print axioms E1.one_answer
#print axioms E1.distinguish_sharp
#print axioms E1.exists_coarsest_iff
#print axioms E1.IsCoarsest.eq_iff
#print axioms E1.IsCoarsest.coarser
#print axioms E1.exists_coarsest_iff_unionClosed
#print axioms E1.union_form_fails_infinite
#print axioms E1.no_smaller_test
#print axioms E1.exists_dynCoarsest_iff
#print axioms E1.exists_dynCoarsest_iff_union
#print axioms E1.IsDynCoarsest.eq_iff
#print axioms E1.IsDynCoarsest.congruence
#print axioms E1.dyn_of_static
#print axioms E1.dyn_not_static
#print axioms E1.dynCompat_of_short
#print axioms E1.dynCompat_of_choose
#print axioms E1.choose_sharp
