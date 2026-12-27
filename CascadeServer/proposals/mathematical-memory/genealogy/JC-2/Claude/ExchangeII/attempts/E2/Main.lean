import Mathlib

set_option autoImplicit false

namespace E2

universe u v w

variable {W : Type u} {A : Type v} {Ans : Type w}

/-- Apply a finite sequence of actions, first letter first. -/
def run (δ : A → W → W) (l : List A) (x : W) : W := l.foldl (fun x a => δ a x) x

@[simp] lemma run_nil (δ : A → W → W) (x : W) : run δ [] x = x := rfl
@[simp] lemma run_cons (δ : A → W → W) (a : A) (l : List A) (x : W) :
    run δ (a :: l) x = run δ l (δ a x) := rfl

/-! ## Statement 1 -/

section One
variable {O : Type w} (δ : A → W → W) (o : W → O)

/-- Same final answers after every sequence of at most `m` actions. -/
def agree (m : ℕ) : Setoid W where
  r x y := ∀ l : List A, l.length ≤ m → o (run δ l x) = o (run δ l y)
  iseqv := ⟨fun _ _ _ => rfl, fun h l hl => (h l hl).symm,
    fun h h' l hl => (h l hl).trans (h' l hl)⟩

lemma agree_succ (m : ℕ) (x y : W) :
    agree δ o (m + 1) x y ↔ agree δ o m x y ∧ ∀ a, agree δ o m (δ a x) (δ a y) := by
  constructor
  · refine fun h => ⟨fun l hl => h l (by omega), fun a l hl => ?_⟩
    exact h (a :: l) (by simpa using hl)
  · rintro ⟨h0, h1⟩ (_ | ⟨a, l⟩) hl
    · exact h0 [] (Nat.zero_le _)
    · exact h1 a l (by simpa using hl)

lemma agree_stable (m : ℕ) (hs : ∀ x y, agree δ o m x y → agree δ o (m + 1) x y)
    (l : List A) : ∀ x y, agree δ o m x y → o (run δ l x) = o (run δ l y) := by
  induction l with
  | nil => exact fun x y h => h [] (Nat.zero_le _)
  | cons a l ih => exact fun x y h => ih _ _ (((agree_succ δ o m x y).1 (hs x y h)).2 a)

theorem distinguish_le [Fintype W] [DecidableEq O] (x y : W)
    (h : ∃ l : List A, o (run δ l x) ≠ o (run δ l y)) :
    ∃ l : List A, l.length ≤ Fintype.card W - (Finset.univ.image o).card ∧
      o (run δ l x) ≠ o (run δ l y) := by
  classical
  set n := Fintype.card W
  set k := (Finset.univ.image o).card with hk
  by_contra hcon
  have hxy : agree δ o (n - k) x y := fun l hl => by
    by_contra hne; exact hcon ⟨l, hl, hne⟩
  let c : ℕ → ℕ := fun m => Nat.card (Quotient (agree δ o m))
  have hc0 : k ≤ c 0 := by
    let f : Quotient (agree δ o 0) → O := Quotient.lift o (fun a b hab => hab [] le_rfl)
    have hf : (Finset.univ.image o : Set O) ⊆ Set.range f := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨Quotient.mk _ a, rfl⟩
    have h1 := Nat.card_mono (Set.finite_range f) hf
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
    exact h1.trans (Finite.card_range_le f)
  have step : ∀ m, m ≤ n - k → c m < c (m + 1) := by
    intro m hm
    have hns : ¬ ∀ a b, agree δ o m a b → agree δ o (m + 1) a b := by
      intro hs
      obtain ⟨l, hl⟩ := h
      exact hl (agree_stable δ o m hs l x y (fun l hl => hxy l (hl.trans hm)))
    push Not at hns
    obtain ⟨a, b, hab, hnab⟩ := hns
    let f : Quotient (agree δ o (m + 1)) → Quotient (agree δ o m) :=
      Quotient.map' id (fun _ _ h => ((agree_succ δ o m _ _).1 h).1)
    have hsur : Function.Surjective f := by
      intro q
      induction q using Quotient.inductionOn with
      | h z => exact ⟨Quotient.mk _ z, rfl⟩
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hsur) (fun e => ?_)
    have hinj := ((Nat.bijective_iff_surjective_and_card f).2 ⟨hsur, e.symm⟩).injective
    have : (Quotient.mk (agree δ o (m + 1)) a) = Quotient.mk _ b :=
      hinj (Quotient.sound (s := agree δ o m) hab)
    exact hnab (Quotient.exact this)
  have grow : ∀ m, m ≤ n - k + 1 → k + m ≤ c m := by
    intro m
    induction m with
    | zero => simpa using hc0
    | succ m ih =>
      intro hm
      have := ih (by omega)
      have := step m (by omega)
      omega
  have htop : c (n - k + 1) ≤ n := by
    have := Nat.card_le_card_of_surjective (Quotient.mk (agree δ o (n - k + 1)))
      Quotient.mk_surjective
    simpa [c, n] using this
  have hkn : k ≤ n := Finset.card_image_le
  have := grow (n - k + 1) le_rfl
  omega

end One

/-- Sharpness: one action, for every `2 ≤ k ≤ n`. -/
theorem sharp (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ (δ : Unit → Fin n → Fin n) (o : Fin n → ℕ) (x y : Fin n),
      (Finset.univ.image o).card = k ∧
      (∃ l : List Unit, o (run δ l x) ≠ o (run δ l y)) ∧
      ∀ l : List Unit, o (run δ l x) ≠ o (run δ l y) → n - k ≤ l.length := by
  let δ : Unit → Fin n → Fin n := fun _ i => ⟨min (i.1 + 1) (n - 1), by omega⟩
  let o : Fin n → ℕ := fun i => i.1 - (n - k)
  have hrun : ∀ (l : List Unit) (i : Fin n), (run δ l i).1 = min (i.1 + l.length) (n - 1) := by
    intro l
    induction l with
    | nil => intro i; simp; omega
    | cons a l ih => intro i; rw [run_cons, ih]; simp only [δ, List.length_cons]; omega
  refine ⟨δ, o, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
  · have : Finset.univ.image o = Finset.range k := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, o]
      constructor
      · rintro ⟨i, rfl⟩; omega
      · intro hz; exact ⟨⟨z + (n - k), by omega⟩, by simp⟩
    rw [this, Finset.card_range]
  · refine ⟨List.replicate (n - k) (), ?_⟩
    simp only [o, hrun, List.length_replicate]; omega
  · intro l hl
    simp only [o, hrun] at hl; omega

/-! ## Statement 2 -/

section Two
variable (H : W → Set Ans) (δ : A → W → W)

/-- Every nonempty group with the same record has a common allowed answer after every sequence. -/
def Suff {β : Type*} (t : W → β) : Prop :=
  ∀ l : List A, ∀ G : Set W, G.Nonempty → (∀ x ∈ G, ∀ y ∈ G, t x = t y) →
    ∃ a, ∀ x ∈ G, a ∈ H (run δ l x)

/-- `s` is sufficient and coarser than every sufficient record. -/
def Coarsest {β : Type u} (s : W → β) : Prop :=
  Suff H δ s ∧ ∀ (γ : Type u) (t : W → γ), Suff H δ t → ∀ x y, t x = t y → s x = s y

def HasCoarsest : Prop := ∃ (β : Type u) (s : W → β), Coarsest H δ s

/-- Compatible after every sequence (answers may differ from sequence to sequence). -/
def Compat (x y : W) : Prop := ∀ l : List A, ∃ a, a ∈ H (run δ l x) ∧ a ∈ H (run δ l y)

lemma compat_step {x y : W} (h : Compat H δ x y) (a : A) : Compat H δ (δ a x) (δ a y) :=
  fun l => h (a :: l)

lemma compat_run {x y : W} (h : Compat H δ x y) (l : List A) :
    Compat H δ (run δ l x) (run δ l y) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih => exact ih (compat_step H δ h a)

lemma compat_refl (hH : ∀ x, (H x).Nonempty) (x : W) : Compat H δ x x :=
  fun l => let ⟨a, ha⟩ := hH (run δ l x); ⟨a, ha, ha⟩

/-- Some sufficient record identifies any compatible pair. -/
lemma exists_merging (hH : ∀ x, (H x).Nonempty) {x y : W} (h : Compat H δ x y) :
    ∃ (γ : Type u) (t : W → γ), Suff H δ t ∧ t x = t y := by
  let r : Setoid W :=
    { r := fun p q => p = q ∨ ((p = x ∨ p = y) ∧ (q = x ∨ q = y))
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm),
        fun h h' => by
          rcases h with rfl | h
          · exact h'
          rcases h' with rfl | h'
          · exact Or.inr h
          exact Or.inr ⟨h.1, h'.2⟩⟩ }
  refine ⟨Quotient r, Quotient.mk r, ?_, Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)⟩
  rintro l G ⟨g, hg⟩ hG
  have hr : ∀ z ∈ G, g = z ∨ ((g = x ∨ g = y) ∧ (z = x ∨ z = y)) :=
    fun z hz => Quotient.exact (hG g hg z hz)
  by_cases hgxy : g = x ∨ g = y
  · obtain ⟨a, hax, hay⟩ := h l
    refine ⟨a, fun z hz => ?_⟩
    have : z = x ∨ z = y := by
      rcases hr z hz with rfl | h
      exacts [hgxy, h.2]
    rcases this with rfl | rfl
    exacts [hax, hay]
  · obtain ⟨a, ha⟩ := hH (run δ l g)
    refine ⟨a, fun z hz => ?_⟩
    rcases hr z hz with rfl | h
    exacts [ha, absurd h.1 hgxy]

/-- A coarsest record identifies exactly the compatible pairs. -/
lemma coarsest_iff_compat (hH : ∀ x, (H x).Nonempty) {β : Type u} (s : W → β)
    (hs : Coarsest H δ s) (x y : W) : s x = s y ↔ Compat H δ x y := by
  constructor
  · intro e l
    obtain ⟨a, ha⟩ := hs.1 l {x, y} ⟨x, Or.inl rfl⟩ (by
      rintro p (rfl | rfl) q (rfl | rfl) <;> simp [e])
    exact ⟨a, ha x (Or.inl rfl), ha y (Or.inr rfl)⟩
  · intro h
    obtain ⟨γ, t, ht, e⟩ := exists_merging H δ hH h
    exact hs.2 γ t ht x y e

/-- The characterization. No finiteness of worlds, actions or answers. -/
theorem hasCoarsest_iff (hH : ∀ x, (H x).Nonempty) :
    HasCoarsest H δ ↔ ∀ x, ∃ a, ∀ y, Compat H δ x y → a ∈ H y := by
  constructor
  · rintro ⟨β, s, hs⟩ x
    obtain ⟨a, ha⟩ := hs.1 [] {y | s x = s y} ⟨x, rfl⟩ (fun p hp q hq => hp.symm.trans hq)
    exact ⟨a, fun y hy => ha y ((coarsest_iff_compat H δ hH s hs x y).2 hy)⟩
  · intro h
    have trans : ∀ x y z, Compat H δ x y → Compat H δ y z → Compat H δ x z := by
      intro x y z hxy hyz l
      obtain ⟨a, ha⟩ := h (run δ l y)
      have hyx : Compat H δ y x := fun l => let ⟨a, p, q⟩ := hxy l; ⟨a, q, p⟩
      exact ⟨a, ha _ (compat_run H δ hyx l), ha _ (compat_run H δ hyz l)⟩
    let r : Setoid W := ⟨Compat H δ, ⟨compat_refl H δ hH,
      fun hxy l => let ⟨a, p, q⟩ := hxy l; ⟨a, q, p⟩, trans _ _ _⟩⟩
    refine ⟨Quotient r, Quotient.mk r, ?_, ?_⟩
    · rintro l G ⟨g, hg⟩ hG
      obtain ⟨a, ha⟩ := h (run δ l g)
      exact ⟨a, fun z hz => ha _ (compat_run H δ (Quotient.exact (hG g hg z hz)) l)⟩
    · intro γ t ht x y e
      refine Quotient.sound (s := r) (fun l => ?_)
      obtain ⟨a, ha⟩ := ht l {x, y} ⟨x, Or.inl rfl⟩ (by
        rintro p (rfl | rfl) q (rfl | rfl) <;> simp [e])
      exact ⟨a, ha x (Or.inl rfl), ha y (Or.inr rfl)⟩

/-- A coarsest dynamic record can be updated under actions without looking again. -/
theorem coarsest_stable (hH : ∀ x, (H x).Nonempty) {β : Type u} (s : W → β)
    (hs : Coarsest H δ s) (a : A) (x y : W) (e : s x = s y) : s (δ a x) = s (δ a y) :=
  (coarsest_iff_compat H δ hH s hs _ _).2
    (compat_step H δ ((coarsest_iff_compat H δ hH s hs _ _).1 e) a)

end Two

/-! ### Static case, and the comparison -/

/-- No actions. -/
abbrev noAct : PEmpty.{1} → W → W := fun a => a.elim

lemma run_noAct (l : List PEmpty.{1}) (x : W) : run noAct l x = x := by
  cases l with
  | nil => rfl
  | cons a _ => exact a.elim

theorem static_iff (H : W → Set Ans) (hH : ∀ x, (H x).Nonempty) :
    HasCoarsest H (noAct (W := W)) ↔ ∀ x, ∃ a, ∀ y, (H x ∩ H y).Nonempty → a ∈ H y := by
  rw [hasCoarsest_iff H _ hH]
  have : ∀ x y, Compat H (noAct (W := W)) x y ↔ (H x ∩ H y).Nonempty := by
    intro x y
    constructor
    · intro h; obtain ⟨a, p, q⟩ := h []; exact ⟨a, p, q⟩
    · rintro ⟨a, p, q⟩ l; exact ⟨a, by rw [run_noAct]; exact p, by rw [run_noAct]; exact q⟩
  simp only [this]

/-- Static existence implies dynamic existence, for any actions. -/
theorem static_imp_dynamic (H : W → Set Ans) (δ : A → W → W) (hH : ∀ x, (H x).Nonempty)
    (h : HasCoarsest H (noAct (W := W))) : HasCoarsest H δ := by
  rw [static_iff H hH] at h
  rw [hasCoarsest_iff H δ hH]
  intro x
  obtain ⟨a, ha⟩ := h x
  exact ⟨a, fun y hy => ha y (hy [])⟩

/-- The converse fails: three worlds, one action. -/
theorem dynamic_not_imp_static :
    ∃ (H : Fin 3 → Set Bool) (δ : Unit → Fin 3 → Fin 3), (∀ x, (H x).Nonempty) ∧
      HasCoarsest H δ ∧ ¬ HasCoarsest H (noAct (W := Fin 3)) := by
  let H : Fin 3 → Set Bool := ![{false}, Set.univ, {true}]
  let δ : Unit → Fin 3 → Fin 3 := fun _ => ![0, 2, 2]
  have hH : ∀ x, (H x).Nonempty := by
    intro x; fin_cases x
    exacts [⟨false, rfl⟩, ⟨false, trivial⟩, ⟨true, rfl⟩]
  refine ⟨H, δ, hH, ?_, ?_⟩
  · rw [hasCoarsest_iff H δ hH]
    have n01 : ¬ Compat H δ 0 1 := fun h => by
      obtain ⟨a, p, q⟩ := h [()]
      simp [H, δ, run] at p q; simp [p] at q
    have n02 : ¬ Compat H δ 0 2 := fun h => by
      obtain ⟨a, p, q⟩ := h []
      simp [H] at p q; simp [p] at q
    have symm : ∀ x y, Compat H δ x y → Compat H δ y x :=
      fun x y h l => let ⟨a, p, q⟩ := h l; ⟨a, q, p⟩
    intro x
    fin_cases x
    · refine ⟨false, fun y hy => ?_⟩
      fin_cases y
      exacts [rfl, (n01 hy).elim, (n02 hy).elim]
    all_goals
      refine ⟨true, fun y hy => ?_⟩
      fin_cases y
      · first | exact (n01 (symm _ _ hy)).elim | exact (n02 (symm _ _ hy)).elim
      · trivial
      · rfl
  · rw [static_iff H hH]
    intro h
    obtain ⟨a, ha⟩ := h 1
    have h0 := ha 0 ⟨false, by simp [H]⟩
    have h2 := ha 2 ⟨true, by simp [H]⟩
    simp [H] at h0 h2; simp [h0] at h2

/-- If the static coarsest record `s` exists, the dynamic one is "`s` after every sequence",
and on finitely many worlds sequences of length at most `n - k` suffice. -/
theorem dynamic_from_static [Fintype W] (H : W → Set Ans) (δ : A → W → W)
    (hH : ∀ x, (H x).Nonempty) {β : Type u} [DecidableEq β] (s : W → β)
    (hs : Coarsest H (noAct (W := W)) s) (x y : W) :
    Compat H δ x y ↔ ∀ l : List A, l.length ≤ Fintype.card W - (Finset.univ.image s).card →
      s (run δ l x) = s (run δ l y) := by
  have key : ∀ p q, s p = s q ↔ (H p ∩ H q).Nonempty := by
    intro p q
    rw [coarsest_iff_compat H _ hH s hs]
    constructor
    · intro h; obtain ⟨a, u, v⟩ := h []; exact ⟨a, u, v⟩
    · rintro ⟨a, u, v⟩ l; exact ⟨a, by rw [run_noAct]; exact u, by rw [run_noAct]; exact v⟩
  constructor
  · exact fun h l _ => (key _ _).2 (h l)
  · intro h l
    refine (key _ _).1 ?_
    by_contra hne
    obtain ⟨l', hl', hne'⟩ := distinguish_le δ s x y ⟨l, hne⟩
    exact hne' (h l' hl')

/-- Without a static coarsest record the `n - k` style bound is lost: `p + q` worlds, one action,
a pair whose first incompatibility needs `p*q - 1` actions. -/
theorem long_words (p q : ℕ) [NeZero p] [NeZero q] (hpq : Nat.Coprime p q) :
    ∃ (H : ZMod p ⊕ ZMod q → Set Bool) (δ : Unit → ZMod p ⊕ ZMod q → ZMod p ⊕ ZMod q)
      (x y : ZMod p ⊕ ZMod q), (∀ z, (H z).Nonempty) ∧ ¬ Compat H δ x y ∧
      ∀ l : List Unit, (¬ ∃ a, a ∈ H (run δ l x) ∧ a ∈ H (run δ l y)) → p * q - 1 ≤ l.length := by
  classical
  let H : ZMod p ⊕ ZMod q → Set Bool := fun z =>
    if z = .inl 0 then {false} else if z = .inr 0 then {true} else Set.univ
  let δ : Unit → ZMod p ⊕ ZMod q → ZMod p ⊕ ZMod q := fun _ => Sum.map (· + 1) (· + 1)
  have hrun : ∀ (l : List Unit) z, run δ l z = Sum.map (· + (l.length : ZMod p))
      (· + (l.length : ZMod q)) z := by
    intro l
    induction l with
    | nil => rintro (z | z) <;> simp
    | cons a l ih =>
      rintro (z | z) <;> rw [run_cons, ih] <;> simp [δ, add_assoc, add_comm (1 : ZMod _)]
  have hne : ∀ z, (H z).Nonempty := by
    intro z; simp only [H]; split_ifs
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩, ⟨true, trivial⟩]
  have hbad : ∀ (a : ZMod p) (b : ZMod q),
      (¬ ∃ c, c ∈ H (.inl a) ∧ c ∈ H (.inr b)) ↔ a = 0 ∧ b = 0 := by
    intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [H, ha, hb]
  have hiff : ∀ l : List Unit,
      (¬ ∃ a, a ∈ H (run δ l (.inl 1)) ∧ a ∈ H (run δ l (.inr 1))) ↔ p * q ∣ l.length + 1 := by
    intro l
    rw [hrun, hrun]
    simp only [Sum.map_inl, Sum.map_inr]
    rw [hbad, add_comm (1 : ZMod p), add_comm (1 : ZMod q), ← Nat.cast_add_one,
      ← Nat.cast_add_one, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => hpq.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
  refine ⟨H, δ, .inl 1, .inr 1, hne, fun h => ?_, fun l hl => ?_⟩
  · have hpos : 0 < p * q := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne p))
      (Nat.pos_of_ne_zero (NeZero.ne q))
    refine (hiff (List.replicate (p * q - 1) ())).2 ?_ (h _)
    rw [List.length_replicate, Nat.sub_add_cancel hpos]
  · have := Nat.le_of_dvd (Nat.succ_pos _) ((hiff l).1 hl)
    omega

/-- Finiteness matters for the weaker "two overlapping handled groups have a handled union" test:
on `ℕ`, it holds, all finite groups have a common answer, and there is no coarsest record. -/
theorem infinite_example :
    let H : ℕ → Set ℕ := fun x => Set.Ici x
    (∀ x, (H x).Nonempty) ∧ (∀ F : Finset ℕ, ∃ a, ∀ x ∈ F, a ∈ H x) ∧
      ¬ HasCoarsest H (noAct (W := ℕ)) := by
  intro H
  have hH : ∀ x, (H x).Nonempty := fun x => ⟨x, Set.self_mem_Ici⟩
  refine ⟨hH, fun F => ⟨F.sup id, fun x hx => Finset.le_sup (f := id) hx⟩, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (static_iff H hH).1 h 0
  have : a + 1 ≤ a := ha (a + 1) ⟨a + 1, Nat.zero_le _, Set.self_mem_Ici⟩
  omega

end E2

#print axioms E2.distinguish_le
#print axioms E2.sharp
#print axioms E2.hasCoarsest_iff
#print axioms E2.coarsest_stable
#print axioms E2.static_iff
#print axioms E2.static_imp_dynamic
#print axioms E2.dynamic_not_imp_static
#print axioms E2.dynamic_from_static
#print axioms E2.long_words
#print axioms E2.infinite_example
